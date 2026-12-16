import LeafTesting.LowerBound.RealRate

namespace C12.Original

theorem exp_lower (d : ℝ) (hd : 0 ≤ d) : Real.exp (-d) ≤ 1-d+d^2/2 := by
  rcases le_total d 1 with h | h
  · have hz : |-d| ≤ 1 := by rwa [abs_neg,abs_of_nonneg hd]
    have e := (abs_le.mp (Real.exp_bound hz (by decide : 0 < 4))).2
    norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_nonneg hd] at e
    have q : d^4 ≤ d^3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) h
    linarith only [q,e,show 0 ≤ d^3 by positivity]
  · rw [Real.exp_neg]
    have x : 2 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have u : (Real.exp d)⁻¹ ≤ (2:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) x
    linarith [sq_nonneg (d-1)]

theorem exp_small : Real.exp 1 ≤ 3 := by
  have e := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))).2
  linarith

end C12.Original
