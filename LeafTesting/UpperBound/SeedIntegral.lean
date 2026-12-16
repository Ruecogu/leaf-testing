import LeafTesting.UpperBound.SeedMeasure
import LeafTesting.Marginal.PlanLength

namespace C12.Panels
open Experts MeasureTheory

theorem sample_integral {A W : Type} (a : Algorithm A W) (xs : List A) (w : W) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (t : Ω → Plan), (∀ z, Valid xs.length (t z)) ∧
      ∀ l : List (A × Bool), l.map Prod.fst = xs → ∀ f : List Bool → ℝ,
        Integrable (fun z => f (play (t z) (l.map Prod.snd))) μ ∧
        (∫ z, f (play (t z) (l.map Prod.snd)) ∂μ) = kernel a l w f := by
  let D := sample a xs w
  let _ : MeasurableSpace D.A := ⊤
  have : MeasurableSingletonClass D.A := ⟨fun _ ↦ trivial⟩
  refine ⟨D.A, inferInstance, D.law.measure, D.law.measure_prob, D.tree, full_sample a xs w, ?_⟩
  intro l hl f
  constructor
  · unfold Original.Law.measure
    apply integrable_finsetSum_measure.mpr
    intro z _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · rw [D.law.mean_eq]
    have h := sample_eq a l w f
    rw [hl] at h
    exact h

end C12.Panels
