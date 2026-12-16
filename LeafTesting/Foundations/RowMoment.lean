import LeafTesting.Foundations.Draws
namespace C12.Sampling

private theorem moment_step (cols xs : List Nat) (r : Nat → Bool) :
    total cols (fun j ↦ 2^((j::xs).length - hits r (j::xs))) =
      (2 * cols.length - hits r cols) * 2^(xs.length - hits r xs) := by
  induction cols with
  | nil => simp [total]
  | cons j cols ih =>
    have hc : hits r cols ≤ cols.length := List.length_filter_le r cols
    have hx : hits r xs ≤ xs.length := List.length_filter_le r xs
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases hj : r j with
    | false =>
      have hm : hits r (j::cols) = hits r cols := by simp [hits, hj]
      have hm' : hits r (j::xs) = hits r xs := by simp [hits, hj]
      rw [hm, hm', List.length_cons, List.length_cons,
        show xs.length + 1 - hits r xs = xs.length - hits r xs + 1 by omega,
        show 2 * (cols.length + 1) - hits r cols = 2 * cols.length - hits r cols + 2 by omega,
        Nat.pow_succ, Nat.add_mul]
      omega
    | true =>
      have hm : hits r (j::cols) = hits r cols + 1 := by simp [hits, hj]
      have hm' : hits r (j::xs) = hits r xs + 1 := by simp [hits, hj]
      rw [hm, hm', List.length_cons, List.length_cons,
        show xs.length + 1 - (hits r xs + 1) = xs.length - hits r xs by omega,
        show 2 * (cols.length + 1) - (hits r cols + 1) = 2 * cols.length - hits r cols + 1 by omega,
        Nat.add_mul]
      omega

private theorem moment_scale {α : Type} (l : List α) (a : Nat) (f : α → Nat) :
    total l (fun x ↦ a * f x) = a * total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [ih]

theorem row_moment (cols : List Nat) (t : Nat) (r : Nat → Bool) :
    total (draws cols t) (fun xs ↦ 2^(xs.length - hits r xs)) = (2*cols.length - hits r cols)^t := by
  induction t with
  | zero => simp [draws,total]
  | succ t ih =>
    rw [total_step]
    simp only [moment_step]
    rw [moment_scale, ih, Nat.pow_succ, Nat.mul_comm]

theorem row_lower (cols : List Nat) (t : Nat) (r : Nat → Bool) (m : Nat) :
    2^(t-m) * total (draws cols t) (fun xs ↦ if hits r xs ≤ m then 1 else 0) ≤
      (2*cols.length - hits r cols)^t := by
  rw [← row_moment, ← moment_scale]
  have h := weighted_mono (draws cols t) (fun _ ↦ 1)
    (fun xs ↦ 2^(t-m) * (if hits r xs ≤ m then 1 else 0))
    (fun xs ↦ 2^(xs.length - hits r xs)) (by
      intro xs hx
      rw [draw_length cols t xs hx]
      split
      · rw [Nat.mul_one]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · simp)
  simpa only [weighted, total, Nat.one_mul] using h

end C12.Sampling
