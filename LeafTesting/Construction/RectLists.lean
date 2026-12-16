import LeafTesting.Foundations.Draws
namespace C12.Matrix
open Sampling

private theorem mem_draws (c : List Nat) (n : Nat) (x : List Nat) :
    x ∈ draws c n ↔ x ⊆ c ∧ x.length = n := by
  induction n generalizing x with
  | zero => cases x <;> simp [draws]
  | succ n ih =>
    cases x with
    | nil => simp [draws]
    | cons a x =>
      simp [draws, ih, List.cons_subset, and_assoc, and_comm, and_left_comm]

private theorem pair_length (us vs : List (List Nat)) :
    (us.flatMap (fun u ↦ vs.map (fun v ↦ (u,v)))).length = us.length * vs.length := by
  induction us with
  | nil => simp
  | cons u us ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem rect_lists (cs rs : List Nat) :
    ∃ l : List (List Nat × List Nat), l.length ≤ cs.length^16*rs.length^32 ∧
      ∀ u v, (u,v) ∈ l ↔ u.Nodup ∧ v.Nodup ∧ u ⊆ rs ∧ v ⊆ cs ∧ u.length = 32 ∧ v.length = 16 := by
  let pairs := (draws rs 32).flatMap (fun u ↦ (draws cs 16).map (fun v ↦ (u,v)))
  refine ⟨pairs.filter (fun x ↦ decide (x.1.Nodup ∧ x.2.Nodup)), ?_, ?_⟩
  · apply Nat.le_trans (List.length_filter_le _ pairs)
    unfold pairs
    rw [pair_length, draws_length, draws_length, Nat.mul_comm]
    exact Nat.le_refl _
  · intro u v
    simp [pairs, mem_draws, and_assoc, and_comm, and_left_comm]

end C12.Matrix
