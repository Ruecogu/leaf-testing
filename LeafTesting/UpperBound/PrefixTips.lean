import LeafTesting.UpperBound.Grid

namespace C12.Upper
open C12.Matrix Dim Empirical

private theorem expert_take (xs : List X) (h : H → Prop) (m : Mask) (n : Nat) :
    expert predict h m (xs.take n) = (expert predict h m xs).take n := by
  induction xs generalizing h m n with
  | nil => simp [expert]
  | cons x xs ih =>
    cases n with
    | zero => simp [expert]
    | succ n => simp only [List.take_succ_cons,expert,ih]

theorem tips_best (T d : Nat) (hd : HasDim predict (fun _ ↦ True) d)
    (x : Nat → X) (y : Nat → Bool) :
    ∃ i ∈ masks T d, rs (List.range T) (fun j ↦
      mistake (tips (((List.range T).take (j+1)).map x) i) (y j)) =
        (Q predict x (List.range T) y : ℝ) := by
  let b := best predict x (List.range T) y
  have bound : ¬ Shat predict (d+1) (fun _ ↦ True) := fun e ↦
    Nat.not_succ_le_self _ (hd.2 _ e)
  obtain ⟨i,l,c,e⟩ := expert_cover predict b ((List.range T).map x) bound True.intro
  refine ⟨i,(mem_masks i _ _).mpr ⟨by simpa using l,c⟩,?_⟩
  have eq (j : Nat) (hj : j ∈ List.range T) :
      tips (((List.range T).take (j+1)).map x) i = predict b (x j) := by
    have le : j + 1 ≤ T := List.mem_range.mp hj
    unfold tips
    rw [List.map_take, expert_take, e, ← List.map_take, ← List.map_take,
      List.take_range, min_eq_left le]
    simp [List.getLast?_range]
  let f := fun j ↦ if predict b (x j) == y j then (0 : Nat) else 1
  refine Eq.trans ?_ (rs_cast (List.range T) f)
  unfold rs
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [eq j hj]
  simp [f,mistake]

end C12.Upper
