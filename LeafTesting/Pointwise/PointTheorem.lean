import LeafTesting.Pointwise.PointGeneral
import LeafTesting.Pointwise.PointLower
namespace C12
open Protocol Elim C12.Star C12.Matrix MeasureTheory Filter
theorem prop_point :
    (∀ {X H : Type} [MeasurableSpace X] [Nonempty X] [Countable H]
    (predict : H → X → Bool) (_hp : ∀ h, Measurable (predict h))
    (m : Nat → Nat) (_hm : Tendsto m atTop atTop),
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop,
      let f := fun x : Fin T → X ↦ excess (List.range T)
        (strategy T ((List.range T).map (extendInput x))) (predict h ∘ extendInput x)
      (∀ x : Nat → X, excess (List.range T) (strategy T ((List.range T).map x))
        (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1)) ∧
      Measurable f ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        Integrable f (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
        v = ∫ x, f x ∂Measure.pi (fun _ : Fin T ↦ μ)} ≤ 2/3*((m T:ℝ)-1)) ∧
    (
    ∃ (x : Nat → X) (o : H), Function.Injective x ∧ (∀ y, predict o y = false) ∧
      IsProbabilityMeasure (geom.map x) ∧
      ∀ (Ω : Nat → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => risk x T (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => risk x T (μ T) (A T) o) atTop atTop) := by
  exact ⟨fun predict hp m hm => point_general predict hp m hm, point_lower⟩
end C12
