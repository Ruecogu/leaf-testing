import LeafTesting.LowerBound.RealRate
import LeafTesting.Construction.RectPower
namespace C12.Original
open Params C12.Matrix

theorem entropy_decay {T k n : ℕ} (r : Ready T k n) (hk : 64 ≤ k) :
    Real.log ((n:ℝ)+1)+n*Real.log ((T:ℝ)^3) + Real.log T ≤ (T:ℝ)/256 := by
  have tp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by have := r.large; omega)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast r.hk
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := r.size; omega)
  have hT : 20736*(k:ℝ)^3 ≤ T := by
    have b : 20736 ≤ k^3 := (by decide : 20736 ≤ 64^3).trans (Nat.pow_le_pow_left hk 3)
    have c : 20736*k^3 ≤ T := calc
      _ ≤ k^3*k^3 := Nat.mul_le_mul_right _ b
      _ = k^6 := (Nat.pow_add k 3 3).symm
      _ ≤ _ := (sixth_le k hk).trans r.lo.le
    exact_mod_cast c
  have fl : 256*(n:ℝ)^2 ≤ T*k := by exact_mod_cast r.fl
  have sq : (2304*(n:ℝ)*k)^2 ≤ (T:ℝ)^2 := by
    have q := mul_le_mul_of_nonneg_right fl (show 0 ≤ 20736*(k:ℝ)^2 by positivity)
    have z := mul_le_mul_of_nonneg_right hT tp.le
    linarith only [q,z]
  have b : 2304*(n:ℝ)*k ≤ T := by nlinarith only [sq,tp]
  have lt : Real.log T ≤ 2*(k:ℝ) := by
    have a := Real.log_le_log tp (show (T:ℝ) ≤ 4^k by exact_mod_cast r.hi)
    rw [Real.log_pow] at a
    have q := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have u : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith only [q]
    linarith only [a,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) k)]
  rw [Real.log_pow]
  norm_num
  have ln := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
  have kl := mul_le_mul_of_nonneg_left kp (Nat.cast_nonneg (α := ℝ) n)
  have nl := mul_le_mul_of_nonneg_right np (Nat.cast_nonneg (α := ℝ) k)
  linarith only [ln,kl,nl,b,lt,mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg (α := ℝ) n)]

end C12.Original
