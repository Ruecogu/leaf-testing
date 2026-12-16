import LeafTesting.Marginal.PaperCutoff
import LeafTesting.Marginal.RootJensen
import LeafTesting.Marginal.OutsideMean
namespace C12.Marginal
open C12.Matrix Filter MeasureTheory
noncomputable section
def envelope (d T : ℕ) (s : Fin T → X) :=
  Real.sqrt (8*T*(cutoff T:ℝ)*Real.log 2) +
  Real.sqrt (8*d*Real.log (Real.exp 1*T)*outsideCount T (exhaustion (cutoff T)) s)
def meanBound (ν : Measure X) (d T : ℕ) :=
  Real.sqrt (8*T*(cutoff T:ℝ)*Real.log 2) +
  Real.sqrt (8*d*Real.log (Real.exp 1*T)*(T*ν.real ((exhaustion (cutoff T) : Set X)ᶜ)))

theorem envelope_mean (ν : Measure X) [IsProbabilityMeasure ν] (d T : ℕ) (ht : 0 < T) :
    let P := Measure.pi (fun _ : Fin T => ν)
    Integrable (envelope d T) P ∧ (∫ s, envelope d T s ∂P) ≤ meanBound ν d T := by
  intro P
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hl : 0 ≤ Real.log (Real.exp 1*T) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp]
    linarith [Real.log_nonneg ht']
  obtain ⟨hf,he⟩ := outside_mean T (exhaustion (cutoff T)) ν
  obtain ⟨hg,hu⟩ := root_jensen P _ hf (outside_nonneg _ _) (8*d*Real.log (Real.exp 1*T)) (by positivity)
  refine ⟨(integrable_const _).add hg,?_⟩
  unfold envelope meanBound
  rw [integral_add (integrable_const _) hg,integral_const,probReal_univ,one_smul]
  rw [he] at hu
  exact add_le_add le_rfl hu

theorem mean_limit (ν : Measure X) [IsProbabilityMeasure ν] (d : ℕ) :
    Tendsto (fun T => meanBound ν d T / scale T) atTop (nhds 0) := by
  have hl : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (cutoff_small.const_mul (8*Real.log 2)).sqrt.add
    (((hl.inv_tendsto_atTop.add_const 1).mul (cutoff_tail ν)).const_mul (8*(d:ℝ))).sqrt
  simp only [mul_zero,Real.sqrt_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T ht
  have t : (1:ℝ) < T := by exact_mod_cast ht
  have p := Real.log_pos t
  have tp : (0:ℝ) < T := by linarith
  unfold meanBound scale
  rw [add_div,← Real.sqrt_div (by positivity),Real.log_mul (by positivity) tp.ne',Real.log_exp,
    ← Real.sqrt_div (by have : 0 ≤ ν.real ((exhaustion (cutoff T) : Set X)ᶜ) := measureReal_nonneg; positivity)]
  simp only [Pi.inv_apply]
  congr 2 <;> field_simp
theorem envelope_limit (ν : Measure X) [IsProbabilityMeasure ν] (d : ℕ) :
    Tendsto (fun T => (∫ s, envelope d T s ∂Measure.pi (fun _ : Fin T => ν)) / scale T)
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (mean_limit ν d) ?_ ?_
  · filter_upwards with T
    apply div_nonneg _ (Real.sqrt_nonneg _)
    exact integral_nonneg (fun _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · filter_upwards [eventually_gt_atTop 0] with T ht
    exact div_le_div_of_nonneg_right (envelope_mean ν d T ht).2 (Real.sqrt_nonneg _)
end
end C12.Marginal
