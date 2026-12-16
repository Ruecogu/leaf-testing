import LeafTesting.Foundations.Decay

namespace C12.Matrix
open Params Sampling

theorem sixth_le (k : Nat) (hk : 64 ≤ k) : k^6 ≤ 4^(k-1) := by
  induction hk with
  | refl => decide
  | @step k hk ih =>
    change 64 ≤ k at hk
    have q := Nat.pow_le_pow_left (by omega : 4*(k+1) ≤ 5*k) 6
    rw [Nat.mul_pow, Nat.mul_pow] at q
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4^6)
    calc
      _ ≤ _ := q
      _ ≤ (4^6*4)*4^(k-1) := Nat.mul_le_mul (by decide) ih
      _ = _ := by
        rw [Nat.mul_assoc, Nat.mul_comm 4 (4^(k-1)), ← Nat.pow_succ,
          show (k-1).succ = k.succ-1 by omega]

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem rect_power {T k n : Nat} (p : Ready T k n) (hk : 64 ≤ k) :
    4*((T^3)^16*(T^5)^32)*(2*n)^512 ≤ T^512 := by
  have sq : (2*n)^2 ≤ T*k := by
    rw [Nat.mul_pow]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2^2 ≤ 256)) p.fl
  have kpower : k^256 ≤ T^43 := by
    calc
      _ ≤ k^(6*43) := Nat.pow_le_pow_right p.hk (by decide)
      _ = (k^6)^43 := Nat.pow_mul .. 
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_trans (sixth_le k hk) (Nat.le_of_lt p.lo)) _
  have tt : 4 ≤ T^5 := by
    have q := p.large
    exact Nat.le_trans (by decide : 4 ≤ (4^12)^5) (Nat.pow_le_pow_left q 5)
  have nn : (2*n)^512 ≤ T^256*T^43 := by
    calc
      _ = ((2*n)^2)^256 := Nat.pow_mul (2*n) 2 256
      _ ≤ (T*k)^256 := Nat.pow_le_pow_left sq _
      _ = T^256*k^256 := Nat.mul_pow .. 
      _ ≤ _ := Nat.mul_le_mul_left _ kpower
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ tt) nn)
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
      ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by have := p.large; omega) (by decide)

end C12.Matrix
