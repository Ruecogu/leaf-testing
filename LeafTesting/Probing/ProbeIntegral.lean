import LeafTesting.Probing.ProbeModel

namespace C12.Probe
open Protocol C12.Matrix MeasureTheory

theorem probe_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (xs : List Nat) (n k : Nat) (π : Ω → Policy)
    (meas : DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) π) (r : Nat → Bool) :
    Integrable (fun ω ↦ chance xs n k (π ω) r r) μ ∧
    (mix (noises xs) μ).real (event xs n k π r) = ∫ ω, chance xs n k (π ω) r r ∂μ := by
  have ops : EventOps (fun p : Ω → Prop ↦ MeasurableSet {ω | p ω}) :=
    ⟨MeasurableSet.univ, MeasurableSet.empty, fun ha hb ↦ ha.inter hb, fun ha hb ↦ ha.union hb⟩
  have hm : MeasurableSet (event xs n k π r) := by
    intro e
    exact execute_preimage ops π meas r e xs.length [] xs
      (fun t ↦ k ≤ hits r ((probePositions t).take n))
  let f : Trial Adaptive.Env Ω → ℝ := fun z ↦
    (indicator r k (first xs n (π z.coin) r z.sample) : ℝ)
  have he : f = (event xs n k π r).indicator 1 := by
    funext z
    by_cases hz : k ≤ hits r (first xs n (π z.coin) r z.sample) <;>
      simp [f, indicator, Set.indicator, event, hz]
  have hf : Measurable f := by
    rw [he]
    exact measurable_const.indicator hm
  have hi (e : Adaptive.Env) : Integrable (fun ω ↦ f ⟨e,ω⟩) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono'
      (hf.comp (section_meas e)).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro w
    simp only [f, indicator]
    split <;> simp
  refine ⟨(rs_integral μ (noises xs) (fun e ω ↦ f ⟨e,ω⟩) hi).1.div_const _, ?_⟩
  refine Eq.trans ?_ (mix_integral (noises xs) (ne xs) μ f hf hi).2
  have hp : ∀ z, 0 ≤ f z := fun z ↦ Nat.cast_nonneg _
  have eq : (fun z ↦ ENNReal.ofReal (f z)) =
      (event xs n k π r).indicator (fun _ ↦ (1 : ENNReal)) := by
    funext z
    rw [he]
    by_cases h : z ∈ event xs n k π r <;> simp [h]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
    hf.aestronglyMeasurable, eq, lintegral_indicator hm, lintegral_const]
  simp [Measure.real]

end C12.Probe
