import LeafTesting.Marginal.ExpFinal

namespace C12.Matrix.Ber.Delayed
open C12.Star MeasureTheory Protocol Filter Adaptive Elim
noncomputable section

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


def advice (a : ℕ → H) (l : List X) (i p : ℕ) :=
  (l[p]?.map (predict (a i))).getD false

def learn (a : ℕ → H) (m : ℕ) : Learner Unit :=
  fun _ l => policy ((List.range m).map (advice a l))

theorem legal (a : ℕ → H) (m : ℕ) : Admissible (learn a m) := by
  intro l hist rem ne c
  exact (Set.to_countable _).measurableSet

theorem upper (a : ℕ → H) (onto : Function.Surjective a)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (h : H) :
    ∀ᶠ T in atTop, ∀ ν : Measure X, IsProbabilityMeasure ν →
      D T ν (Measure.dirac ()) (learn a (m T)) h ≤ 2/3*((m T:ℝ)-1) := by
  obtain ⟨i,rfl⟩ := onto h
  filter_upwards [hm.eventually (eventually_gt_atTop i)] with T hi ν pr
  have ii := C12.Star.excess_int T (Marginal.act T (learn a (m T))) (fun s => legal a _ _)
    ((Measure.pi (fun _ : Fin T => ν)).prod (Measure.dirac ()))
    (fun s => predict (a i) ∘ Elim.extendInput s)
  unfold D
  refine (integral_mono ii (integrable_const (2/3*((m T:ℝ)-1))) ?_).trans ?_
  · intro w
    let x := Elim.extendInput w.1
    apply represented T (m T) _ _ (advice a ((List.range T).map x) i)
    · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    · simp
    · intro p hp
      simp [advice,x,List.mem_range.mp hp]
  · simp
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


private theorem finite_block (h : H) : ∃ N, ∀ x : X, N < x.val.1 → predict h x = false := by
  obtain ⟨f,i,_,rfl⟩ := h
  cases i with
  | none => exact ⟨0,fun _ _ => rfl⟩
  | some z =>
    obtain ⟨b,i⟩ := z
    refine ⟨b,?_⟩
    intro x hx
    exact ite_eq_right (ne_of_lt hx)

theorem missed_support (a : ℕ → H) : ∃ (x : ℕ → X) (h : ℕ → H),
    Function.Injective x ∧ (∀ i j, predict (h i) (x j) = decide (i = j)) ∧
    ∀ j i, i < j+1 → predict (a i) (x j) = false := by
  choose b hb using fun i => finite_block (a i)
  let n := fun j : ℕ => start + j + 1 + ∑ i ∈ Finset.range (j+1), b i
  have strict : StrictMono n := by
    apply strictMono_nat_of_lt_succ
    intro j
    unfold n
    rw [Finset.sum_range_succ b (j+1)]
    omega
  have ht (i : ℕ) : start ≤ n i := by unfold n; omega
  have tp (i : ℕ) : 0 < n i := Nat.lt_of_lt_of_le (by decide : 0 < start) (ht i)
  let c := fun i ↦ Classical.choose (first_col (n i) (ht i))
  have hc (i : Nat) : (1 ≤ c i ∧ c i ≤ (n i)^3) ∧ tables (n i) 1 (c i) = true :=
    Classical.choose_spec (first_col (n i) (ht i))
  let x : Nat → X := fun i ↦ ⟨(n i,c i),ht i,(hc i).1⟩
  let h : Nat → H := fun i ↦ ⟨family start tables (some (n i,1)),some (n i,1),
    ⟨ht i,Nat.le_refl _,Nat.pow_pos (tp i)⟩,rfl⟩
  refine ⟨x,h,?_,?_,?_⟩
  · intro i j eq
    exact strict.injective (show n i = n j from congrArg (fun z : X ↦ z.val.1) eq)
  · intro i j
    change (if n i = n j then tables (n i) 1 (c j) else false) = _
    by_cases q : i = j
    · subst j; simp [(hc i).2]
    · simp [strict.injective.eq_iff,q]


  · intro j i hi
    apply hb
    have le := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    change b i < n j
    unfold n
    omega
end
end C12.Matrix.Ber.Delayed
