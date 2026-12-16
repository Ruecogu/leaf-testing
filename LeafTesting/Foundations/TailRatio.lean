import Init

namespace C12.Params

theorem tail_ratio (T k W cap R : Nat) (ht : 128 ≤ T) (hk : 0 < k) (hi : T ≤ 4^k)
    (tail : 4^(2*k)*cap ≤ W) :
    127*(W*R) ≤ 128*(R*W - 4^(k-1)*(cap*R)) := by
  have step : 128 * 4^(k-1) ≤ 4^(2*k) := by
    calc
      _ ≤ 4^k * 4^(k-1) := Nat.mul_le_mul_right _ (Nat.le_trans ht hi)
      _ = 4^(k+(k-1)) := (Nat.pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have budget : 128 * (4^(k-1)*(cap*R)) ≤ W*R := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right R (Nat.le_trans (Nat.mul_le_mul_right cap step) tail)
  rw [Nat.mul_comm R W]
  omega

theorem ceil_strict (T k : Nat) (hk : 0 < k) (lo : 4^(k-1) < T) :
    4^k < 4*T := by
  calc
    _ = 4^(k-1+1) := by rw [Nat.sub_add_cancel hk]
    _ = 4*4^(k-1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left lo (by decide)

theorem tail_square (T k : Nat) (ht : 0 < T) (hk : 0 < k) (lo : 4^(k-1) < T) :
    (4^(2*k))^2*T < 256*T^5 := by
  calc
    _ = (4^k)^4*T := by rw [Nat.mul_comm 2 k, Nat.pow_mul, ← Nat.pow_mul]
    _ < (4*T)^4*T := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (ceil_strict T k hk lo) (by decide)) ht
    _ = 256*T^5 := by rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_succ]

end C12.Params
