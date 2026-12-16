import LeafTesting.Construction.EntropyOrder
import LeafTesting.Construction.EntropyLittle
namespace C12.Original
open C12.Matrix Filter
theorem entropy_limit :
    Tendsto (fun T : ℕ =>
      let k := ⌈Real.logb 4 (T:ℝ)⌉₊
      let n := ⌊Real.sqrt ((k:ℝ)/T)/16*T⌋₊
      (Real.log ((n:ℝ)+1) + n*Real.log ((T:ℝ)^3))/T) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds entropy_little ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with T ht
    have t : (1:ℝ) ≤ T := by exact_mod_cast ht
    exact div_nonneg (add_nonneg (Real.log_nonneg (by simp))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_pow₀ t)))) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop start] with T ht
    obtain ⟨r,hk,_⟩ := trial_params T ht
    exact div_le_div_of_nonneg_right (entropy_order r hk) (Nat.cast_nonneg _)
end C12.Original
