import Init
namespace C12.Params

theorem square_exp (r : Nat) : (r+1)^2 ≤ 4^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ 4 r]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

theorem growth_factor (T k : Nat) (large : 4^12 ≤ T) (hk : 0 < k)
    (lo : 4^(k-1) < T) : 4096*k ≤ T := by
  by_cases small : k ≤ 4096
  · omega
  · have h := square_exp (k-1)
    rw [Nat.sub_add_cancel hk, Nat.pow_two] at h
    exact Nat.le_trans (Nat.mul_le_mul_right k (by omega : 4096 ≤ k)) (Nat.le_trans h (Nat.le_of_lt lo))

theorem factor_to_floor (T k n c : Nat) (factor : 256 * (c*c) * k ≤ T)
    (fu : T*k < 256*(n+1)^2) : c*k ≤ n := by
  by_cases h : c*k ≤ n
  · exact h
  · have q := Nat.mul_le_mul_right k factor
    have le : n+1 ≤ c*k := by omega
    have z := Nat.mul_le_mul_left 256 (Nat.mul_le_mul le le)
    rw [Nat.pow_two] at fu
    have e : 256 * (c*k * (c*k)) = 256 * (c*c) * k * k := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [e] at z
    omega

theorem growth (T k n : Nat) (large : 4^12 ≤ T) (hk : 0 < k) (lo : 4^(k-1) < T)
    (hi : T ≤ 4^k) (fl : 256*n^2 ≤ T*k) (fu : T*k < 256*(n+1)^2) :
    2*k+2 ≤ n ∧ n ≤ T := by
  have power := Nat.le_trans large hi
  have two : 2 ≤ k := by
    by_cases h : 2 ≤ k
    · exact h
    · have e : k = 1 := by omega
      rw [e] at power
      omega
  have g := growth_factor T k large hk lo
  have b := factor_to_floor T k n 4 g fu
  have u := Nat.mul_le_mul_left T (by omega : k ≤ T)
  constructor
  · exact Nat.le_trans (by omega : 2*k + 2 ≤ 4*k) b
  · by_cases h : n ≤ T
    · exact h
    · have q := Nat.mul_le_mul (by omega : T+1 ≤ n) (by omega : T+1 ≤ n)
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at fl q
      omega

/-- For any fixed multiplier, this explicit threshold gives the eventual lower bound. -/
theorem eventual_growth (T k n c : Nat) (large : (256 * (c*c))^2 ≤ T)
    (hk : 0 < k) (lo : 4^(k-1) < T) (fu : T*k < 256*(n+1)^2) : c*k ≤ n := by
  apply factor_to_floor T k n c _ fu
  let a := 256 * (c*c)
  by_cases small : k ≤ a
  · exact Nat.le_trans (Nat.mul_le_mul_left a small) (by simpa only [Nat.pow_two] using large)
  · have h := square_exp (k-1)
    rw [Nat.sub_add_cancel hk, Nat.pow_two] at h
    exact Nat.le_trans (Nat.mul_le_mul_right k (by omega : a ≤ k))
      (Nat.le_trans h (Nat.le_of_lt lo))

end C12.Params
