import LeafTesting.Marginal.CutoffBound
namespace C12.Panels
open C12.Matrix Marginal MeasureTheory Filter

theorem panel_limit (ν : Measure X) [IsProbabilityMeasure ν] (d : ℕ) (f : ℕ → H → ℝ)
    (legal : ∀ T, 0 < T → f T ∈ achievable T ν)
    (bound : ∀ T, 0 < T → ∀ h,
      f T h ≤ (∫ s, envelope d T s ∂Measure.pi (fun _ : Fin T => ν))) :
    Tendsto (fun T => worst (f T) / scale T) atTop (nhds 0) ∧
    Tendsto (fun T => V T ν / scale T) atTop (nhds 0) := by
  have hw : Tendsto (fun T => worst (f T) / scale T) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (envelope_limit ν d) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T ht
      let h := Classical.arbitrary H
      exact div_nonneg (((bounds (legal T ht) h).1).trans (below (legal T ht) h)) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with T ht
      exact div_le_div_of_nonneg_right (ciSup_le (bound T ht)) (Real.sqrt_nonneg _)
  refine ⟨hw,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_⟩
  · filter_upwards with T
    exact div_nonneg (range_V T ν).1 (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with T ht
    exact div_le_div_of_nonneg_right (value_upper (legal T ht) (below (legal T ht)))
      (Real.sqrt_nonneg _)

end C12.Panels
