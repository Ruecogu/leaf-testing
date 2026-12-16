import LeafTesting.Marginal.DualTune
namespace C12.Dual
open Filter

theorem scale_atTop : Tendsto Marginal.scale atTop atTop := by
  have ht : Tendsto (fun T : ℕ ↦ (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp ht
  refine Real.tendsto_sqrt_atTop.comp (show Tendsto
    (fun T : ℕ ↦ (T:ℝ)*Real.log T) atTop atTop from ?_)
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with T h
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h

theorem scale_limit (f : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, 0 ≤ f T ∧ f T ≤ ε * Marginal.scale T + 1) :
    Tendsto (fun T => f T / Marginal.scale T) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [h (ε/2) hp, scale_atTop.eventually (eventually_gt_atTop (1/(ε/2))),
    scale_atTop.eventually (eventually_gt_atTop 0)] with T hf ht hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hf.1 hs.le), div_lt_iff₀ hs]
  linarith only [hf.2, (div_lt_iff₀ hp).mp ht]

theorem sqrt_scale_limit :
    Tendsto (fun T : ℕ ↦ Real.sqrt (T:ℝ) / Marginal.scale T) atTop (nhds 0) := by
  have ht : Tendsto (fun T : ℕ ↦ (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ht)
  refine hl.inv_tendsto_atTop.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with T h
  change (Real.sqrt (Real.log T))⁻¹ = _
  rw [Marginal.scale, Real.sqrt_mul h.le, ← one_div]
  exact (mul_div_mul_left _ _ (Real.sqrt_pos.mpr h).ne' |>.symm).trans (by rw [mul_one])

end C12.Dual
