import LeafTesting.UpperBound.SeedMeasure
import LeafTesting.Marginal.CutoffBound

namespace C12.Panels
open C12.Matrix Original Marginal MeasureTheory

theorem seed_risk {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Original.Law A) (T d : ℕ) (ht : 0 < T) (L : Learner A) (ν : Measure X)
    [IsProbabilityMeasure ν] (h : H)
    (b : ∀ s : Fin T → X, P.avg (fun z => Elim.excess (List.range T) (act T L s z)
      (predict h ∘ Elim.extendInput s)) ≤ envelope d T s) :
    D T ν P.measure L h ≤ (∫ s, envelope d T s ∂Measure.pi (fun _ : Fin T => ν)) := by
  have := P.measure_prob
  let μ := Measure.pi (fun _ : Fin T ↦ ν)
  let f := fun w : (Fin T → X) × A ↦ Elim.excess (List.range T) (act T L w.1 w.2)
    (predict h ∘ Elim.extendInput w.1)
  have nn (w) : 0 ≤ f w := (Star.excess_bounds _ _ _).1
  have joint : Integrable f (μ.prod P.measure) :=
    Star.excess_int T (act T L) (by
      intro s hist rem ne c
      exact (Set.to_countable _).measurableSet) _ (fun s ↦ predict h ∘ Elim.extendInput s)
  have section_int (s : Fin T → X) : Integrable (fun z ↦ f (s,z)) P.measure := by
    apply (integrable_const (μ := P.measure) (T:ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (nn _)]
    exact (Star.excess_bounds _ _ _).2
  have env := (envelope_mean ν d T ht).1
  have en (s : Fin T → X) : 0 ≤ envelope d T s :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change (∫ w, f w ∂μ.prod P.measure) ≤ ∫ s, envelope d T s ∂μ
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg en)).mp
  rw [ofReal_integral_eq_lintegral_ofReal joint (Filter.Eventually.of_forall nn),
    ofReal_integral_eq_lintegral_ofReal env (Filter.Eventually.of_forall en),
    lintegral_prod _ (measurable_of_countable _).aemeasurable]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal (section_int s)
    (Filter.Eventually.of_forall (fun z ↦ nn (s,z))), P.mean_eq]
  exact ENNReal.ofReal_le_ofReal (b s)

end C12.Panels
