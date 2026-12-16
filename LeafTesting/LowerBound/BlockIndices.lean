import LeafTesting.Construction.MatrixModel

namespace C12.Matrix
open Sampling Params

def indices (m : Nat) : List Nat := (List.range m).map Nat.succ

theorem indices_length (m : Nat) : (indices m).length = m := by
  simp [indices]

theorem indices_nd (m : Nat) : (indices m).Nodup := by
  exact List.Pairwise.map Nat.succ (R := fun a b : Nat ↦ a ≠ b) (fun _ _ ne e ↦ ne (Nat.succ.inj e)) List.nodup_range

theorem mem_indices (i m : Nat) : i ∈ indices m ↔ 1 ≤ i ∧ i ≤ m := by
  cases i with
  | zero => simp [indices]
  | succ i => simp [indices]; omega

theorem table_ready (T : Nat) (ht : 4^64 ≤ T) :
    ∃ k n, Ready T k n ∧ Huge T ∧ 64 ≤ k := by
  obtain ⟨k,n,p⟩ := ready_exists T (Nat.le_trans (by decide : 4^12 ≤ 4^64) ht)
  refine ⟨k,n,p,Nat.le_trans (by decide : (256*(4096*4096))^2 ≤ 4^64) ht,?_⟩
  apply Nat.le_of_not_gt
  intro lt
  have q := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : k ≤ 63)
  exact (by decide : ¬ 4^64 ≤ 4^63) (Nat.le_trans ht (Nat.le_trans p.hi q))

end C12.Matrix
