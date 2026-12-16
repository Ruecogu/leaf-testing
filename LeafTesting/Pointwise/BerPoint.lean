import LeafTesting.LowerBound.BernoulliStatement
import LeafTesting.Pointwise.PointTheorem

/- Adapt StarSupport and PointLower to the Bernoulli witnesses.
   The geometry, index sampling, learner and charge integral are unchanged. -/
namespace C12.Matrix.Ber
open Dim
private theorem first_col (T : Nat) (ht : start ≤ T) :
    ∃ j, (1 ≤ j ∧ j ≤ T^3) ∧ tables T 1 j = true := by
  obtain ⟨k,n,p,_,q⟩ := selected T ht
  have tp : 0 < T := Nat.lt_of_lt_of_le (by decide : 0 < start) ht
  have hi : 1 ≤ 1 ∧ 1 ≤ T^5 := ⟨Nat.le_refl _,Nat.pow_pos tp⟩
  have a := q.density 1 ((mem_indices _ _).mpr hi)
  rw [cols,indices_length] at a
  have np : 0 < n := by have := p.size; have := p.hk; omega
  have h : 0 < hits (tables T 1) (cols T) := by
    have b := (show 0 < 3*n*T^3 by positivity).trans_le a
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.mul_zero] at b
    exact (lt_irrefl _) b
  unfold hits at h
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
  obtain ⟨m,e⟩ := List.mem_filter.mp hj
  exact ⟨j,(mem_indices _ _).mp m,e⟩

theorem star_support : ∃ (x : Nat → X) (h : Nat → H) (o : H),
    Function.Injective x ∧ (∀ i j, predict (h i) (x j) = decide (i = j)) ∧
    ∀ y, predict o y = false := by
  have ht (i : Nat) : start ≤ start+i := Nat.le_add_right _ _
  have tp (i : Nat) : 0 < start+i := Nat.lt_of_lt_of_le (by decide : 0 < start) (ht i)
  let c := fun i ↦ Classical.choose (first_col (start+i) (ht i))
  have hc (i : Nat) : (1 ≤ c i ∧ c i ≤ (start+i)^3) ∧ tables (start+i) 1 (c i) = true :=
    Classical.choose_spec (first_col (start+i) (ht i))
  let x : Nat → X := fun i ↦ ⟨(start+i,c i),ht i,(hc i).1⟩
  let h : Nat → H := fun i ↦ ⟨family start tables (some (start+i,1)),some (start+i,1),
    ⟨ht i,Nat.le_refl _,Nat.pow_pos (tp i)⟩,rfl⟩
  refine ⟨x,h,⟨family start tables none,none,True.intro,rfl⟩,?_,?_,fun _ ↦ rfl⟩
  · intro i j eq
    exact Nat.add_left_cancel (show start+i = start+j from congrArg (fun z : X ↦ z.val.1) eq)
  · intro i j
    change (if start+i = start+j then tables (start+i) 1 (c j) else false) = _
    by_cases q : i = j
    · subst j; simp [(hc i).2]
    · simp [q]


open C12.Star MeasureTheory Protocol Filter
noncomputable section
def risk {Ω : Type} [MeasurableSpace Ω] (x : Nat → X) (T : Nat)
    (μ : Measure Ω) (A : Learner Ω) (h : H) :=
  ∫ w, Elim.excess (List.range T) (onStar x T A w.1 w.2)
    (predict h ∘ x ∘ extIndex w.1) ∂trialLaw μ geom T

theorem point_lower :
    ∃ (x : Nat → X) (o : H), Function.Injective x ∧ (∀ y, predict o y = false) ∧
      IsProbabilityMeasure (geom.map x) ∧
      ∀ (Ω : Nat → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => risk x T (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => risk x T (μ T) (A T) o) atTop atTop := by
  obtain ⟨x,h,o,inj,pos,neg⟩ := star_support
  refine ⟨x,o,inj,neg,⟨by rw [Measure.map_apply (measurable_of_countable x) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_⟩
  intro Ω ms μ prob A legal sub
  let π := fun T => onStar x T (A T)
  have hp (T) (s) : DecisionFibers (fun p => MeasurableSet {ω | p ω}) (π T s) := legal T _
  let a := fun T => experiment T extIndex (π T)
  have eq (T) (g : H) :
      risk x T (μ T) (A T) g = ∫ w, charge T (a T)
        (fun z => predict g ∘ x ∘ extIndex z.coin.1) w ∂joint T (μ T) :=
    (charge_integral T extIndex (π T) (hp T) (trialLaw (μ T) geom T)
      (fun s => predict g ∘ x ∘ extIndex s)).symm
  have base (T) : (fun z : Space T (Ω T) => predict o ∘ x ∘ extIndex z.coin.1) = zero := by
    funext z j
    exact neg _
  simp only [eq,base]
  apply divergence (fun T => joint T (μ T)) a (fun i => geom.real {i})
    (fun i => by rw [geom_point]; positivity) (fun T => regular T (μ T) _ (hp T))
  intro i
  have row (T) : (fun z : Space T (Ω T) => predict (h i) ∘ x ∘ extIndex z.coin.1) = mark (a T) i := by
    funext z j
    exact pos i _
  simpa only [eq,row] using sub (h i)
end

open Elim
theorem prop_point :
    (∀ {X H : Type} [MeasurableSpace X] [Nonempty X] [Countable H]
    (predict : H → X → Bool) (_hp : ∀ h, Measurable (predict h))
    (m : Nat → Nat) (_hm : Tendsto m atTop atTop),
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop,
      let f := fun x : Fin T → X ↦ excess (List.range T)
        (strategy T ((List.range T).map (extendInput x))) (predict h ∘ extendInput x)
      (∀ x : Nat → X, excess (List.range T) (strategy T ((List.range T).map x))
        (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1)) ∧
      Measurable f ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        Integrable f (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
        v = ∫ x, f x ∂Measure.pi (fun _ : Fin T ↦ μ)} ≤ 2/3*((m T:ℝ)-1)) ∧
    (
    ∃ (x : Nat → X) (o : H), Function.Injective x ∧ (∀ y, predict o y = false) ∧
      IsProbabilityMeasure (geom.map x) ∧
      ∀ (Ω : Nat → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => risk x T (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => risk x T (μ T) (A T) o) atTop atTop) := by
  exact ⟨fun predict hp m hm => point_general predict hp m hm, point_lower⟩

local instance : Nonempty X := ⟨⟨(start,1),le_rfl,by decide,by decide⟩⟩

theorem point_upper (m : Nat → Nat) (hm : Tendsto m atTop atTop) :
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop,
      let f := fun x : Fin T → X ↦ excess (List.range T)
        (strategy T ((List.range T).map (extendInput x))) (predict h ∘ extendInput x)
      (∀ x : Nat → X, excess (List.range T) (strategy T ((List.range T).map x))
        (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1)) ∧
      Measurable f ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        Integrable f (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
        v = ∫ x, f x ∂Measure.pi (fun _ : Fin T ↦ μ)} ≤ 2/3*((m T:ℝ)-1) := by
  let _ : Countable H := (show Function.Injective (encodeHyp : H → Nat) from
    fun _ _ e ↦ encodeHyp_inj e).countable
  exact point_general predict (fun _ _ _ ↦ trivial) m hm

end C12.Matrix.Ber
