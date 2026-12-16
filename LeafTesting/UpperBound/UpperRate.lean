import LeafTesting.LowerBound.PoolTheorem
import LeafTesting.UpperBound.ExpertQ
namespace C12.Upper
open C12.Dim C12.Matrix

private theorem log_masks (T d : Nat) (ht : 1 ≤ T) :
    Real.log ((masks T d).length : ℝ) ≤ 1 + d * Real.log T := by
  have t : (0:ℝ) < T := by exact_mod_cast ht
  have m : (0:ℝ) < (masks T d).length := by exact_mod_cast masks_pos T d
  have b : (T:ℝ)^T * (masks T d).length ≤ (1+(T:ℝ))^T * T^d := by
    have a := masks_scaled 1 T ht T d
    simp only [one_pow, Nat.mul_one] at a
    exact_mod_cast a
  have e := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at e
  have r := Real.log_le_sub_one_of_pos (show 0 < (1+(T:ℝ))/T by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at r
  have q := mul_le_mul_of_nonneg_right r t.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ t.ne'] at q
  linarith

theorem tuning (T d : Nat) (ht : start ≤ T) (hd : 1 ≤ d) (hu : d ≤ 20) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ Real.log ((masks T d).length : ℝ)/γ + 2*γ*T + 1 ≤
      3*Real.sqrt ((d:ℝ)*T*Real.log T) := by
  have t0 : 2^32 ≤ T := le_trans (by decide : 2^32 ≤ start) ht
  have t : (2048:ℝ) ≤ T := by exact_mod_cast (show 2048 ≤ T by omega)
  have tp : (0:ℝ) < T := by linarith
  have a : (1:ℝ) ≤ d := by exact_mod_cast hd
  have b : (d:ℝ) ≤ 20 := by exact_mod_cast hu
  have lo : 16 ≤ Real.log T := by
    have q := Real.log_le_log (by positivity : (0:ℝ) < 2^32) (by exact_mod_cast t0 : (2:ℝ)^32 ≤ T)
    rw [Real.log_pow] at q
    have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at z
    norm_num at q z
    linarith
  have high : Real.log T ≤ (T:ℝ)/32 + 31 := by
    have q := Real.log_le_sub_one_of_pos (show 0 < (T:ℝ)/32 by positivity)
    rw [Real.log_div tp.ne' (by norm_num)] at q
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)]
  let S := Real.sqrt ((d:ℝ)*T*Real.log T)
  have dl : 16 ≤ (d:ℝ)*Real.log T := by nlinarith only [a,lo]
  have du : (d:ℝ)*Real.log T ≤ T := by
    have q := mul_le_mul_of_nonneg_right b (show 0 ≤ Real.log T by linarith)
    linarith
  have sq : S^2 = (d:ℝ)*T*Real.log T := Real.sq_sqrt (by
    have : 0 ≤ Real.log T := by linarith
    positivity)
  have sn : 0 ≤ S := Real.sqrt_nonneg _
  have sl : 12 ≤ S := by nlinarith only [sn,t,sq,mul_le_mul_of_nonneg_right dl tp.le]
  have su : S ≤ T := by nlinarith only [sn,tp,sq,mul_le_mul_of_nonneg_right du tp.le]
  have sp : 0 < S := by linarith
  refine ⟨3*S/(4*T), by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  have logn := log_masks T d (by omega)
  have h : Real.log ((masks T d).length : ℝ) / (3*S/(4*T)) ≤ 17*S/12 := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have q : 16*Real.log ((masks T d).length : ℝ) ≤ 17*((d:ℝ)*Real.log T) := by linarith
    linarith only [sq, mul_le_mul_of_nonneg_right q tp.le]
  change _ ≤ 3*S
  have e : 2*(3*S/(4*T))*T = 3*S/2 := by field_simp; ring
  rw [e]
  linarith only [h,sl]

end C12.Upper
