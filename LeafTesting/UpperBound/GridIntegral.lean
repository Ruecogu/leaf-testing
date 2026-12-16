import LeafTesting.Probability.CoinProd
namespace C12.Dual
open C12.Matrix Upper MeasureTheory Sampling

theorem grid_integral {S : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (T : Nat) (ht : 0 < T) (P : Measure S) [IsProbabilityMeasure P]
    (f : S → List Nat → ℝ) (b : ∀ s l, 0 ≤ f s l ∧ f s l ≤ T) :
    let μ := mix (draws (List.range T) T) (Measure.dirac ())
    Integrable (fun s => gridAvg T T (f s)) P ∧
      (∫ w, f w.1 w.2.sample ∂P.prod μ) = ∫ s, gridAvg T T (f s) ∂P := by
  let l := draws (List.range T) T
  have ne : l ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [draws_length, List.length_range]
    exact Nat.pow_pos ht
  have hi (u : List Nat) : Integrable (fun s ↦ f s u) P := by
    apply (integrable_const (μ := P) (T:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs,abs_of_nonneg (b s u).1]
    exact (b s u).2
  have hm : Measurable (fun w : S × Trial (List Nat) Unit ↦ f w.1 w.2.sample) := by
    apply measurable_from_prod_countable_right
    intro s
    apply of_sections
    intro u
    exact measurable_const (a := f s u)
  have hz : Measurable (fun z : Trial (List Nat) S ↦ f z.coin z.sample) :=
    of_sections _ (fun _ ↦ measurable_of_countable _)
  refine ⟨(rs_integral P l (fun u s ↦ f s u) hi).1.div_const (l.length:ℝ),?_⟩
  rw [coin_prod P l ne, integral_map coin_meas.aemeasurable hm.aestronglyMeasurable]
  exact (mix_integral l ne P _ hz hi).2

end C12.Dual
