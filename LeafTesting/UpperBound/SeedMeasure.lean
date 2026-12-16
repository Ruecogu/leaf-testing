import LeafTesting.UpperBound.SeedLaw
import LeafTesting.Probability.Integration

namespace C12.Original.Law
open MeasureTheory
variable {A : Type} [Fintype A] [MeasurableSpace A] (P : Law A)

noncomputable def measure : Measure A :=
  ∑ a, ENNReal.ofReal (P.w a) • Measure.dirac a

theorem measure_prob : IsProbabilityMeasure P.measure := by
  constructor
  unfold measure
  rw [sum_apply]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ P.nn a),P.norm,ENNReal.ofReal_one]

theorem mean_eq [MeasurableSingletonClass A] (f : A → ℝ) :
    (∫ a, f a ∂P.measure) = P.avg f := by
  have hi (a : A) (_ : a ∈ Finset.univ) :
      Integrable f (ENNReal.ofReal (P.w a) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [measure, integral_finsetSum_measure hi, avg]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (P.nn a), smul_eq_mul]

end C12.Original.Law
