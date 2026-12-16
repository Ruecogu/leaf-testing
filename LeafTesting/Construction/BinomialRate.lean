import LeafTesting.UpperBound.SharpCount
namespace C12.Original

theorem choose_rate (n k : Nat) (hk : 0 < k) (hkn : k ≤ n) (p : ℝ) (hp : 0 ≤ p)
    (h : 256*n*p ≤ k) :
    (n.choose k : ℝ)*p^k ≤ (Real.exp 1*n*p/k)^k ∧
    (Real.exp 1*n*p/k)^k ≤ (Real.exp 1/256)^k ∧
    (Real.exp 1/256)^k ≤ 1/4^(3*k) := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨?_,?_,?_⟩
  · have c : (n.choose k : ℝ) ≤ (Real.exp 1 / k * n)^k := by
      apply le_trans _ (Real.sum_choose_le_exp_pow hkn)
      exact Finset.single_le_sum (f := fun i ↦ (n.choose i : ℝ))
        (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    apply le_trans (mul_le_mul_of_nonneg_right c (pow_nonneg hp k))
    rw [← mul_pow,div_mul_eq_mul_div,div_mul_eq_mul_div]
  · apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ kp (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le]
  · have e : Real.exp 1 ≤ 4 := by
      have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
      rw [Real.log_inv] at l
      rw [← Real.log_le_log_iff (Real.exp_pos _) (by norm_num),Real.log_exp,
        show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith
    rw [pow_mul,one_div,← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    norm_num
    linarith only [e]

end C12.Original
