import LeafTesting.LowerBound.SideMean
namespace C12.Marginal
open MeasureTheory

theorem root_jensen {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : Integrable f P) (hn : ∀ x, 0 ≤ f x) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun x => Real.sqrt (c*f x)) P ∧
      (∫ x, Real.sqrt (c*f x) ∂P) ≤ Real.sqrt (c*∫ x, f x ∂P) := by
  let g := fun x => Real.sqrt (c*f x)
  have sq (x : Ω) : (g x)^2 = c*f x := Real.sq_sqrt (mul_nonneg hc (hn x))
  have nn (x : Ω) : 0 ≤ g x := Real.sqrt_nonneg _
  have ig : Integrable g P := by
    have hm : AEStronglyMeasurable g P :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (hf.const_mul c).aestronglyMeasurable
    refine ((hf.const_mul c).add (integrable_const (1:ℝ))).mono' hm
      (Filter.Eventually.of_forall ?_)
    intro x
    change ‖g x‖ ≤ c*f x + 1
    rw [Real.norm_eq_abs,abs_of_nonneg (nn x)]
    linarith only [sq x, sq_nonneg (g x-1), nn x]
  refine ⟨ig,?_⟩
  let m := ∫ x, g x ∂P
  have h := integral_mono (ig.const_mul (2*m))
    ((hf.const_mul c).add (integrable_const (m^2))) (by
      intro x
      change 2*m*g x ≤ c*f x + m^2
      linarith only [sq x, sq_nonneg (g x-m)])
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.const_mul c) (integrable_const (m^2)), integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  change 2*m*m ≤ c*(∫ x, f x ∂P) + m^2 at h
  change m ≤ _
  exact Real.le_sqrt (integral_nonneg nn) (mul_nonneg hc (integral_nonneg hn)) |>.mpr
    (by linarith only [h])

end C12.Marginal
