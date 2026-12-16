import LeafTesting.Pointwise.Survival
import LeafTesting.Pointwise.ElimBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace C12.Elim
open Protocol Adaptive Filter MeasureTheory

private theorem run_congr (cs : List Rule) (r g : Rule) (e : Env)
    (xs : List Nat) (hist : History) (he : ∀ p ∈ xs, r p = g p) :
    let h := execute (policy cs) r e xs.length hist xs
    h = execute (policy cs) g e xs.length hist xs ∧ Counts.bCount r h = Counts.bCount g h := by
  induction xs generalizing hist with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have tail := fun y ↦ ih (y :: hist) (fun p hp ↦ he p (List.mem_cons_of_mem x hp))
    simp only [List.length_cons, execute, List.cons_ne_nil, ↓reduceDIte, policy, List.erase_cons_head,
      he x (by simp)]
    split
    · exact ⟨congrArg (List.cons _) (tail _).1,(tail _).2⟩
    · refine ⟨congrArg (List.cons _) (tail _).1,?_⟩
      simp only [Counts.bCount, he x (by simp), (tail (.skip x)).2]

private theorem represented (T m : Nat) (cs : List Rule) (r g : Rule) (hg : g ∈ cs)
    (len : cs.length = m) (he : ∀ p ∈ List.range T, r p = g p) :
    excess (List.range T) (policy cs) r ≤ 2/3*((m:ℝ)-1) := by
  have pos : 1 ≤ m := len ▸ List.length_pos_of_mem hg
  have eq (e : Env) := run_congr cs r g e (List.range T) [] he
  have b (e : Env) : Counts.bCount r (play (List.range T) (policy cs) r e) ≤ 0 := by
    unfold play
    rw [(eq e).2, (eq e).1]
    exact Nat.le_of_eq (no_miss _ _ _ _ hg)
  have z (e : Env) : zeros (play (List.range T) (policy cs) r e) ≤ m-1 := by
    unfold play
    rw [(eq e).1]
    have h := (survival (List.range T) cs g e).2.1 hg
    unfold play at h
    omega
  simpa only [Nat.cast_zero, zero_add, Nat.cast_sub pos, Nat.cast_one] using
    mean_bound _ _ _ List.nodup_range 0 (m-1) b z

theorem point_upper {X H : Type} [Countable H] (predict : H → X → Bool)
    (m : Nat → Nat) (hm : Tendsto m atTop atTop) :
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop, ∀ x : Nat → X,
      excess (List.range T) (strategy T ((List.range T).map x)) (predict h ∘ x) ≤
        2/3*((m T:ℝ)-1) := by
  cases isEmpty_or_nonempty H with
  | inl empty => exact ⟨fun _ _ ↦ policy [],fun h ↦ isEmptyElim h⟩
  | inr full =>
    obtain ⟨enum,onto⟩ := exists_surjective_nat H
    let mk := fun (l : List X) (i p : Nat) ↦ (l[p]?.map (predict (enum i))).getD false
    refine ⟨fun T l ↦ policy ((List.range (m T)).map (mk l)),?_⟩
    intro h
    obtain ⟨i,rfl⟩ := onto h
    filter_upwards [hm.eventually (eventually_gt_atTop i)] with T hi x
    apply represented T (m T) _ _ (mk ((List.range T).map x) i)
    · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    · simp
    · intro p hp
      simp [mk, List.mem_range.mp hp]

private theorem excess_nonneg (T : Nat) (π : Policy) (r : Rule) :
    0 ≤ excess (List.range T) π r := by
  unfold excess
  apply div_nonneg _ (by positivity)
  apply sub_nonneg.mpr
  apply Nat.cast_le.mpr
  have h := adaptive_loss (List.range T) (fun _ ↦ 0) π r List.nodup_range
  omega

theorem point_integral {X H : Type} [Countable H] (predict : H → X → Bool)
    (m : Nat → Nat) (hm : Tendsto m atTop atTop) :
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (x : Ω → Nat → X),
      let f := fun ω ↦ excess (List.range T) (strategy T ((List.range T).map (x ω)))
        (predict h ∘ x ω)
      AEStronglyMeasurable f μ → Integrable f μ ∧
        (∫ ω, f ω ∂μ) ≤ 2/3*((m T:ℝ)-1) := by
  obtain ⟨A,hA⟩ := point_upper predict m hm
  refine ⟨A, fun h ↦ ?_⟩
  filter_upwards [hA h] with T hb
  intro Ω _ μ _ x f hf
  let c := 2/3*((m T:ℝ)-1)
  have hi : Integrable f μ := by
    apply (integrable_const (μ := μ) c).mono' hf
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (excess_nonneg _ _ _)]
    exact hb _
  refine ⟨hi, ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi (integrable_const c) (fun ω ↦ hb (x ω))

end C12.Elim
