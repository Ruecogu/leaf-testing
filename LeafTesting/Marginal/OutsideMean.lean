import LeafTesting.LowerBound.SideMean
import LeafTesting.Probability.WordLaw

namespace C12.Marginal
open C12.Matrix MeasureTheory
open scoped Classical

noncomputable def outsideCount (T : ℕ) (F : Finset X) (s : Fin T → X) : ℝ :=
  ∑ i, if s i ∈ F then 0 else 1

theorem outside_nonneg (T : ℕ) (F : Finset X) (s : Fin T → X) :
    0 ≤ outsideCount T F s :=
  Finset.sum_nonneg (fun _ _ ↦ by split <;> norm_num)

theorem outside_mean (T : ℕ) (F : Finset X) (ν : Measure X) [IsProbabilityMeasure ν] :
    let P := Measure.pi (fun _ : Fin T => ν)
    Integrable (outsideCount T F) P ∧
      (∫ s, outsideCount T F s ∂P) = T*ν.real ((F:Set X)ᶜ) := by
  intro P
  let f := fun i (s : Fin T → X) ↦ if s i ∈ F then (0:ℝ) else 1
  have each (i : Fin T) : Integrable (f i) P ∧
      (∫ s, f i s ∂P) = ν.real ((F:Set X)ᶜ) := by
    let A : Set (Fin T → X) :=
      (({i} : Finset (Fin T)) : Set (Fin T)).pi (fun _ ↦ (F : Set X)ᶜ)
    have hm : MeasurableSet A := (Set.to_countable A).measurableSet
    have im : Measurable (f i) := measurable_of_countable _
    have hp (s) : 0 ≤ f i s := by unfold f; split <;> norm_num
    constructor
    · apply (integrable_const (μ := P) (1:ℝ)).mono' im.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun s ↦ by unfold f; split <;> simp)
    have e : (fun s ↦ ENNReal.ofReal (f i s)) = A.indicator (fun _ ↦ (1:ENNReal)) := by
      funext s
      by_cases h : s i ∈ F <;> simp [A,f,h]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
      im.aestronglyMeasurable,e,lintegral_indicator hm,lintegral_const]
    simp only [Measure.restrict_apply_univ, one_mul, P, A, Measure.pi_pi_finset,
      Finset.prod_singleton, Measure.real]
  have hi (i : Fin T) (_ : i ∈ Finset.univ) := (each i).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold outsideCount
  rw [integral_finsetSum _ hi]
  simp only [fun i ↦ (each i).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end C12.Marginal
