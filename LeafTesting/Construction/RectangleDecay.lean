import LeafTesting.LowerBound.RealRate
namespace C12.Original
open Params C12.Matrix

private theorem cancel_rect (A t b : ℝ) (ha : 0 < A) (ht : 0 < t) :
    t^208*(b/(A*t^256)) = 1/A/t^48*b := by
  field_simp

private theorem rect_small (A t b : ℝ) (ha : 1 ≤ A) (ht : 1 ≤ t)
    (hb : b ≤ t^47) : 1/A/t^48*b ≤ 1/t := by
  have tp : 0 < t := by linarith
  have ap : 0 < A := by linarith
  calc
    _ ≤ 1/A/t^48*t^47 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 1/A/t := by field_simp
    _ ≤ 1/t := div_le_div_of_nonneg_right ((div_le_one ap).mpr ha) tp.le

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem rectangle_decay {T k n : ℕ} (r : Ready T k n) (hk : 64 ≤ k)
    (p : ℝ) (sq : p^2 = k/(256*(T:ℝ))) :
    ((T:ℝ)^3)^16*(T^5:ℝ)^32*p^512 = (1:ℝ)/16^512/T^48*k^256 ∧
    ((T:ℝ)^3)^16*(T^5:ℝ)^32*p^512 ≤ 1/(T:ℝ) := by
  have ht : 1 ≤ T := by have := r.large; omega
  have tp : 0 < (T:ℝ) := by exact_mod_cast ht
  have eq : ((T:ℝ)^3)^16*(T^5:ℝ)^32*p^512 = (1:ℝ)/16^512/T^48*k^256 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, show p^512 = (p^2)^256 from pow_mul p 2 256,
      sq, div_pow, mul_pow, show (256:ℝ) = 16^2 by norm_num, ← pow_mul]
    exact cancel_rect _ _ _ (by positivity) tp
  refine ⟨eq,eq.le.trans ?_⟩
  apply rect_small _ _ _ (one_le_pow₀ (by norm_num)) (by exact_mod_cast ht)
  have bound : k^256 ≤ T^47 := by
    calc
      _ ≤ k^(6*47) := Nat.pow_le_pow_right r.hk (by decide)
      _ = (k^6)^47 := Nat.pow_mul ..
      _ ≤ _ := Nat.pow_le_pow_left ((sixth_le k hk).trans r.lo.le) _
  exact_mod_cast bound

end C12.Original
