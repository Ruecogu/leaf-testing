import LeafTesting.Marginal.Dual
namespace C12.Dual
open Upper C12.Matrix Dim

theorem pointAt_map (T : Nat) (x : Nat → X) (j : Nat) (hj : j ∈ List.range T) :
    pointAt ((List.range T).map x) j = x j := by
  simp [pointAt, List.mem_range.mp hj]

private theorem expert_prefix (xs : List X) (h : H → Prop) (m : Mask) (n : Nat) :
    expert predict h m (xs.take n) = (expert predict h m xs).take n := by
  induction xs generalizing h m n with
  | nil => simp [expert]
  | cons x xs ih =>
    cases n with
    | zero => simp [expert]
    | succ n => simp only [List.take_succ_cons,expert,ih]

theorem cover (T d : Nat) (hd : Dim.HasDim predict (fun _ => True) d) (F : Finset X)
    (g : Bool → ℝ) (x : Nat → X) (h : H) :
    let a := advice T d F g ((List.range T).map x)
    ∃ i : Bool → Mask, (∀ u, i u ∈ a.M u) ∧
      ∀ j ∈ List.range T, a.b j (i (a.side j)) = predict h (x j) := by
  classical
  have bound : ¬ Shat predict (d+1) (fun _ ↦ True) := fun e ↦
    Nat.not_succ_le_self _ (hd.2 _ e)
  obtain ⟨i,l,c,e⟩ := expert_cover predict h ((List.range T).map x) bound True.intro
  let m := F.toList.map (predict h)
  have head : m ∈ headMasks F := by
    have len : m.length = F.card := by simp [m]
    exact (mem_masks m _ _).mpr ⟨len, List.count_le_length.trans len.le⟩
  refine ⟨fun u ↦ if u then i else m,?_,?_⟩
  · intro u
    cases u with
    | false => exact head
    | true => exact (mem_masks i _ _).mpr ⟨by simpa using l,c⟩
  · intro j hj
    by_cases mem : x j ∈ F
    · have hm : x j ∈ F.toList := by simpa using mem
      simp [advice, pointAt_map T x j hj, mem, m, List.getElem?_idxOf hm]
    · have le : j+1 ≤ T := List.mem_range.mp hj
      have q : forecast ((List.range T).map x) j i = predict h (x j) := by
        unfold forecast tips
        rw [expert_prefix,e,← List.map_take,← List.map_take,List.take_range,min_eq_left le]
        simp [List.getLast?_range]
      simp [advice, pointAt_map T x j hj, mem, q]

end C12.Dual
