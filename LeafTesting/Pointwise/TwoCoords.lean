import LeafTesting.LowerBound.PoolTheorem
import Mathlib.MeasureTheory.Constructions.Pi
namespace C12.Star
open MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Nat) [IsProbabilityMeasure ν]

abbrev trialLaw (T : Nat) := (Measure.pi (fun _ : Fin T => ν)).prod μ

def coordHit {T : Nat} (i : Nat) (j : Fin T) (w : (Fin T → Nat) × Ω) : ℝ :=
  if w.1 j = i then 1 else 0

private theorem rect_integral (T i : Nat) (s : Finset (Fin T))
    (f : (Fin T → Nat) × Ω → ℝ)
    (eq : ∀ w, f w = if ∀ j ∈ s, w.1 j = i then 1 else 0) :
    Integrable f (trialLaw μ ν T) ∧
      (∫ w, f w ∂trialLaw μ ν T) = (ν.real {i})^s.card := by
  let A : Set (Fin T → Nat) := (s : Set (Fin T)).pi (fun _ => {i})
  let E : Set ((Fin T → Nat) × Ω) := A ×ˢ Set.univ
  have hm : MeasurableSet E := (Set.to_countable A).measurableSet.prod MeasurableSet.univ
  have fe : f = E.indicator (fun _ => (1:ℝ)) := by
    funext w
    rw [eq]
    simp [E,A,Set.indicator,Set.mem_pi]
  have hf : Measurable f := fe.symm ▸ (measurable_const.indicator hm)
  have hp (w) : 0 ≤ f w := by rw [eq]; split <;> norm_num
  constructor
  · refine (integrable_const (μ := trialLaw μ ν T) (1 : ℝ)).mono'
      hf.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro w
    rw [eq]
    split <;> simp
  have e : (fun w => ENNReal.ofReal (f w)) = E.indicator (fun _ => (1 : ENNReal)) := by
    funext w
    rw [fe]
    by_cases h : w ∈ E <;> simp [h]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
    hf.aestronglyMeasurable, e, lintegral_indicator hm, lintegral_const]
  simp only [Measure.restrict_apply_univ, one_mul, E, A, trialLaw, Measure.prod_prod,
    Measure.pi_pi_finset, measure_univ, mul_one, Finset.prod_const, ENNReal.toReal_pow, Measure.real]

theorem coord_mean (T i : Nat) (j : Fin T) :
    Integrable (coordHit i j) (trialLaw μ ν T) ∧
      (∫ w, coordHit i j w ∂trialLaw μ ν T) = ν.real {i} := by
  simpa using rect_integral μ ν T i {j} (coordHit i j) (by intro w; simp [coordHit])

theorem coord_pair (T i : Nat) (j k : Fin T) (hne : j ≠ k) :
    Integrable (fun w => coordHit i j w * coordHit i k w) (trialLaw μ ν T) ∧
      (∫ w, coordHit i j w * coordHit i k w ∂trialLaw μ ν T) = (ν.real {i})^2 := by
  simpa [hne] using rect_integral μ ν T i {j,k} (fun w => coordHit i j w * coordHit i k w)
    (by intro w; by_cases h : w.1 j = i <;> simp [coordHit,h])

end
end C12.Star
