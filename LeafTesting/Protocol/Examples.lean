import LeafTesting.LowerBound.PoolTheorem
namespace C12.Matrix
open Dim Empirical

/-- Entries are both correct, newly wrong, newly correct, both wrong. -/
theorem paired_counts (lost : ℕ) :
    (∃ both gained neither : ℕ, both + lost = 68 ∧ both + gained = 76 ∧
      both + lost + gained + neither = 128) ↔ lost ≤ 52 := by
  constructor
  · rintro ⟨both,gained,neither,a,b,c⟩
    omega
  · intro h
    exact ⟨68-lost,8+lost,52-lost,by omega,by omega,by omega⟩

/-- The conditional probability of a positive label under uniform four-valued noise. -/
noncomputable def positiveAt (h : H) (x : X) : ℝ :=
  (sumFour (fun u ↦ if Loss.label (predict h x) u then 1 else 0) : ℝ) / 4

theorem hindsight_gap (T : ℕ) (ht : start ≤ T) :
    ∃ (h : H) (x : X), x.val.1 = T ∧ (∀ z, predict h z = false) ∧
      positiveAt h x = 1/4 ∧ 0 < positiveAt h x ∧
      Q predict (fun _ ↦ x) [0] (fun _ ↦ true) <
        errors [0] (predict h ∘ (fun _ ↦ x)) (fun _ ↦ true) := by
  obtain ⟨k,n,p,_,q⟩ := selected T ht
  have tp : 0 < T := Nat.lt_of_lt_of_le (by decide : 0 < start) ht
  have hi : 1 ≤ 1 ∧ 1 ≤ T^5 := ⟨le_rfl,Nat.pow_pos tp⟩
  have d := q.dense 1 ((mem_indices _ _).mpr hi)
  unfold hits at d
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) d))
  obtain ⟨m,e⟩ := List.mem_filter.mp hj
  let x : X := ⟨(T,j),ht,(mem_indices _ _).mp m⟩
  let h : H := ⟨family start tables none,none,True.intro,rfl⟩
  let g : H := ⟨family start tables (some (T,1)),some (T,1),⟨ht,hi⟩,rfl⟩
  have hz (z : X) : predict h z = false := by simp [predict,h,evaluate,family,block]
  have hg : predict g x = true := by simp [predict,g,evaluate,family,block,x,e]
  have prob : positiveAt h x = 1/4 := by
    unfold positiveAt
    rw [hz]
    have a : sumFour (fun u ↦ if Loss.label false u then 1 else 0) = 1 := by decide
    rw [a,Nat.cast_one]
  refine ⟨h,x,rfl,hz,prob,by rw [prob]; norm_num,?_⟩
  apply lt_of_le_of_lt (Q_le _ _ _ _ g)
  simp [errors,hz,hg]

end C12.Matrix
