import LeafTesting.Probability.Experiment
open MeasureTheory
open scoped ENNReal
namespace C12.Matrix

structure Trial (S Ω : Type) where
  sample : S
  coin : Ω

variable {S Ω : Type} [MeasurableSpace Ω]
instance trialSpace : MeasurableSpace (Trial S Ω) where
  MeasurableSet' A := ∀ s : S, MeasurableSet {ω : Ω | Trial.mk s ω ∈ A}
  measurableSet_empty := fun _ ↦ MeasurableSet.empty
  measurableSet_compl := fun _ h s ↦ (h s).compl
  measurableSet_iUnion := by
    intro f hf s
    change MeasurableSet ((Trial.mk s) ⁻¹' (⋃ i, f i))
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion (fun i ↦ hf i s)

theorem section_meas (s : S) : Measurable (Trial.mk s : Ω → Trial S Ω) :=
  fun _ h ↦ h s

theorem of_sections {Y : Type} [MeasurableSpace Y] (f : Trial S Ω → Y)
    (h : ∀ s, Measurable (fun ω ↦ f ⟨s,ω⟩)) : Measurable f :=
  fun _ m s ↦ h s m

noncomputable def mix (l : List S) (μ : Measure Ω) : Measure (Trial S Ω) :=
  ((l.length : ℝ≥0∞)⁻¹) • (l.map (fun s ↦ μ.map (Trial.mk s))).sum

end C12.Matrix
