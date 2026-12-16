import LeafTesting.LowerBound.PoolTheorem

namespace C12.Matrix
open Dim

private theorem first_col (T : Nat) (ht : start ≤ T) :
    ∃ j, (1 ≤ j ∧ j ≤ T^3) ∧ tables T 1 j = true := by
  obtain ⟨_,_,_,_,q⟩ := selected T ht
  have tp : 0 < T := Nat.lt_of_lt_of_le (by decide : 0 < start) ht
  have hi : 1 ≤ 1 ∧ 1 ≤ T^5 := ⟨Nat.le_refl _,Nat.pow_pos tp⟩
  have h := q.dense 1 ((mem_indices _ _).mpr hi)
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

end C12.Matrix
