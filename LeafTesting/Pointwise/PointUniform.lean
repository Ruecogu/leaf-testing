import LeafTesting.Pointwise.PointUpper
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Filter
noncomputable section
namespace C12.Elim
open Protocol

variable {X H : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  [Nonempty X] [Countable H]

def extendInput {T : Nat} (x : Fin T → X) (j : Nat) : X :=
  if h : j < T then x ⟨j,h⟩ else Classical.arbitrary X

theorem point_uniform (predict : H → X → Bool)
    (m : Nat → Nat) (hm : Tendsto m atTop atTop) :
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop,
      let f := fun x : Fin T → X ↦ excess (List.range T)
        (strategy T ((List.range T).map (extendInput x))) (predict h ∘ extendInput x)
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        Integrable f (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
        v = ∫ x, f x ∂Measure.pi (fun _ : Fin T ↦ μ)} ≤ 2/3*((m T:ℝ)-1) := by
  obtain ⟨A,ha⟩ := point_integral predict m hm
  refine ⟨A, fun h ↦ ?_⟩
  filter_upwards [ha h] with T hb
  intro f
  have meas : Measurable f := measurable_of_countable f
  have bound (μ : Measure X) [IsProbabilityMeasure μ] :=
    hb (Measure.pi (fun _ : Fin T ↦ μ)) extendInput meas.aestronglyMeasurable
  refine ⟨fun μ hmμ ↦ (bound μ).1, csSup_le ?_ ?_⟩
  · exact ⟨_,Measure.dirac (Classical.arbitrary X),inferInstance,rfl⟩
  · rintro v ⟨μ,hμ,rfl⟩
    exact (bound μ).2

end C12.Elim
