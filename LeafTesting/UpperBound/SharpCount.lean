import LeafTesting.UpperBound.UpperRate
namespace C12.Upper
open C12.Dim

theorem sharp_count (T d : Nat) (hd : 1 ≤ d) (hdt : d ≤ T) :
    ((masks T d).length : ℝ) ≤ (Real.exp 1 * T / d)^d := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have tp : (0:ℝ) < T := by exact_mod_cast hd.trans hdt
  have mp : (0:ℝ) < (masks T d).length := by exact_mod_cast masks_pos T d
  have h : (T:ℝ)^T * (d:ℝ)^d * (masks T d).length ≤ ((d:ℝ)+T)^T * (T:ℝ)^d := by
    exact_mod_cast masks_scaled d T hdt T d
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) mp.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at l
  have q := Real.log_le_sub_one_of_pos (show 0 < ((d:ℝ)+T)/T by positivity)
  rw [Real.log_div (by positivity) tp.ne'] at q
  have u := mul_le_mul_of_nonneg_right q tp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ tp.ne'] at u
  apply (Real.log_le_log_iff mp (by positivity)).mp
  rw [Real.log_pow, Real.log_div (by positivity) dp.ne',
    Real.log_mul (Real.exp_pos _).ne' tp.ne', Real.log_exp]
  linarith

theorem count_binary (T d : Nat) : (masks T d).length ≤ 2^T := by
  simpa using masks_scaled 1 1 (by decide) T d

theorem sharp_gamma_lt_one (T d : Nat) (ht : 1 ≤ T) :
    Real.sqrt (Real.log ((masks T d).length : ℝ) / (2*T)) < 1 := by
  have tp : (0:ℝ) < T := by exact_mod_cast ht
  have mp : (0:ℝ) < (masks T d).length := by exact_mod_cast masks_pos T d
  have l := Real.log_le_log mp (show ((masks T d).length : ℝ) ≤ 2^T by
    exact_mod_cast count_binary T d)
  rw [Real.log_pow] at l
  have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left u tp.le]

end C12.Upper
