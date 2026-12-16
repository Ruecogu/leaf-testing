import LeafTesting.Foundations.Draws

namespace C12.Sampling

private def bad (xs : List Nat) : Nat := if xs.Nodup then 0 else 1

private theorem head_sum (cols xs : List Nat) (nd : cols.Nodup) :
    total cols (fun j ↦ bad (j::xs)) ≤ cols.length * bad xs + xs.length := by
  by_cases h : xs.Nodup
  · have e : total cols (fun j ↦ bad (j::xs)) =
        (cols.filter (fun j ↦ decide (j ∈ xs))).length := by
      clear nd
      induction cols with
      | nil => rfl
      | cons j js ih =>
        by_cases m : j ∈ xs <;>
          simp [total, bad, h, m, Nat.add_comm] at ih ⊢ <;> omega
    rw [e]
    have sub : cols.filter (fun j ↦ decide (j ∈ xs)) ⊆ xs := by
      intro j hj
      exact of_decide_eq_true (List.mem_filter.mp hj).2
    exact Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter _) sub) (Nat.le_add_left _ _)
  · simp only [bad, List.nodup_cons, h, and_false, ↓reduceIte, total_const, Nat.mul_one]
    omega

private theorem step_aux (cols : List Nat) (t : Nat) (nd : cols.Nodup) :
    total (draws cols (t+1)) bad ≤ cols.length * total (draws cols t) bad + cols.length^t*t := by
  rw [total_step, ← draws_length]
  have ht := draw_length cols t
  generalize draws cols t = ys at ht ⊢
  induction ys with
  | nil => simp [total]
  | cons x xs ih =>
    have bound := head_sum cols x nd
    rw [ht x (by simp)] at bound
    have rest := ih (fun y hy ↦ ht y (List.mem_cons_of_mem x hy))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.succ_mul] at bound rest ⊢
    omega

private theorem pair_succ (t : Nat) : (t+1)*((t+1)-1) = t*(t-1) + 2*t := by
  cases t with
  | zero => rfl
  | succ t => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]; omega

theorem collision (cols : List Nat) (t : Nat) (nd : cols.Nodup) :
    2*cols.length*total (draws cols t) (fun xs ↦ if xs.Nodup then 0 else 1) ≤
      t*(t-1)*cols.length^t := by
  change 2*cols.length*total (draws cols t) bad ≤ _
  induction t with
  | zero => simp [draws,total,bad]
  | succ t ih =>
    refine Nat.le_trans (Nat.mul_le_mul_left _ (step_aux cols t nd)) ?_
    rw [pair_succ, Nat.pow_succ, Nat.add_mul, Nat.mul_add]
    apply Nat.add_le_add
    · exact (show 2 * cols.length * (cols.length * total (draws cols t) bad) =
          2 * cols.length * total (draws cols t) bad * cols.length by ac_rfl) ▸
          (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih)
    · exact Nat.le_of_eq (by ac_rfl)

end C12.Sampling
