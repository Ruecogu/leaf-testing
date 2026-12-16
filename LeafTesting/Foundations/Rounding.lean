import Init

namespace C12.Params

/-- A predicate holding at zero and failing at b changes somewhere before b. -/
private theorem crossing (P : Nat → Prop) (hp : P 0) (b : Nat) (hb : ¬ P b) :
    ∃ n, P n ∧ ¬ P (n+1) := by
  induction b with
  | zero => contradiction
  | succ b ih =>
    by_cases h : P b
    · exact ⟨b,h,hb⟩
    · exact ih h

theorem round_exists (T : Nat) (ht : 2 ≤ T) :
    ∃ k n : Nat, 0 < k ∧ 4^(k-1) < T ∧ T ≤ 4^k ∧
      256*n^2 ≤ T*k ∧ T*k < 256*(n+1)^2 := by
  have hT : T ≤ 4^T :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide : 2 ≤ 4) T)
  obtain ⟨j,hj,hu⟩ := crossing (fun j ↦ 4^j < T)
    (by simp; omega) T (Nat.not_lt.mpr hT)
  let k := j + 1
  have large : T*k < 256*(T*k+1)^2 :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)))
  obtain ⟨n,hn,hv⟩ := crossing (fun n ↦ 256*n^2 ≤ T*k)
    (by simp) (T*k+1) (Nat.not_le.mpr large)
  exact ⟨k, n, Nat.succ_pos j, hj, Nat.le_of_not_gt hu, hn, Nat.lt_of_not_ge hv⟩

theorem round_unique {T k n l m : Nat}
    (a : 0 < k ∧ 4^(k-1) < T ∧ T ≤ 4^k ∧ 256*n^2 ≤ T*k ∧ T*k < 256*(n+1)^2)
    (b : 0 < l ∧ 4^(l-1) < T ∧ T ≤ 4^l ∧ 256*m^2 ≤ T*l ∧ T*l < 256*(m+1)^2) :
    k = l ∧ n = m := by
  have ke : k = l := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt fun h ↦ Nat.not_lt.mpr
        (Nat.le_trans b.2.2.1 (Nat.pow_le_pow_right (by decide : 0 < 4)
          (by omega : l ≤ k-1))) a.2.1
    · exact Nat.le_of_not_gt fun h ↦ Nat.not_lt.mpr
        (Nat.le_trans a.2.2.1 (Nat.pow_le_pow_right (by decide : 0 < 4)
          (by omega : k ≤ l-1))) b.2.1
  subst l
  refine ⟨rfl, Nat.le_antisymm ?_ ?_⟩
  · exact Nat.le_of_not_gt fun h ↦ Nat.not_lt.mpr
      (Nat.le_trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left h 2)) a.2.2.2.1) b.2.2.2.2
  · exact Nat.le_of_not_gt fun h ↦ Nat.not_lt.mpr
      (Nat.le_trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left h 2)) b.2.2.2.1) a.2.2.2.2

end C12.Params
