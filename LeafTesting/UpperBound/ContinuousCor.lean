import LeafTesting.UpperBound.PrefixExperts
import LeafTesting.UpperBound.SharpCount
namespace C12.Matrix.Ber
open Dim Upper

theorem sharp_rate (T d : ℕ) (hd : 1 ≤ d) (hdt : d ≤ T) (hl : 8 ≤ Real.log T) :
    Real.sqrt (8*T*Real.log (masks T d).length) ≤ 3*Real.sqrt ((d:ℝ)*T*Real.log T) := by
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have tp : (0:ℝ) < T := by exact_mod_cast hd.trans hdt
  have mp : (0:ℝ) < (masks T d).length := by exact_mod_cast masks_pos T d
  have q := Real.log_le_log mp (sharp_count T d hd hdt)
  have pos : (0:ℝ) < d := by linarith
  rw [Real.log_pow,Real.log_div (by positivity) pos.ne',
    Real.log_mul (Real.exp_pos _).ne' tp.ne',Real.log_exp] at q
  have est : 8 * Real.log (masks T d).length ≤ 9 * d * Real.log T := by
    have a : 8 * (1 + Real.log T - Real.log d) ≤ 9 * Real.log T := by
      linarith [Real.log_nonneg dp]
    linarith [mul_le_mul_of_nonneg_left a pos.le]
  have ln : 0 ≤ Real.log T := by linarith
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_left est tp.le]

theorem log_start (T : ℕ) (ht : start ≤ T) : 8 ≤ Real.log T := by
  have u : 2^16 ≤ T := le_trans (by decide : 2^16 ≤ start) ht
  have q := Real.log_le_log (by positivity : (0:ℝ) < 2^16) (by exact_mod_cast u : (2:ℝ)^16 ≤ T)
  rw [Real.log_pow] at q
  have z := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at q z
  linarith

theorem cor_continuous :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d ∧
      ∀ T ≥ start,
      (127:ℝ)/8192 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤ value .pool T ∧
      value .pool T ≤ value .list T ∧
      value .list T ≤ value .online T ∧
      value .online T ≤ Real.sqrt (8*T*Real.log (masks T d).length) ∧
      Real.sqrt (8*T*Real.log (masks T d).length) ≤ 3*Real.sqrt ((d:ℝ)*T*Real.log T) := by
  obtain ⟨d,hd,hu,dim⟩ := dimension
  refine ⟨d,hd,hu,dim,?_⟩
  intro T ht
  have hdt := hu.trans ((show 20 ≤ start by decide).trans ht)
  obtain ⟨l,m,n,b⟩ := lower_chain T ht _ (continuous_bound T d (hd.trans hdt) hd dim)
  exact ⟨l,m,n,b,sharp_rate T d hd hdt (log_start T ht)⟩
end C12.Matrix.Ber
