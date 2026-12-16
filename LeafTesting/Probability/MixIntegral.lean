import LeafTesting.Probability.Joint
namespace C12.Matrix
open MeasureTheory
open scoped ENNReal
variable {S Ω : Type} [MeasurableSpace Ω]

private theorem sum_integral (l : List S) (μ : Measure Ω)
    (f : Trial S Ω → ℝ) (hm : Measurable f) (hi : ∀ s, Integrable (fun ω ↦ f ⟨s,ω⟩) μ) :
    Integrable f (l.map (fun s ↦ μ.map (Trial.mk s))).sum ∧
    (∫ z, f z ∂(l.map (fun s ↦ μ.map (Trial.mk s))).sum) =
      rs l (fun s ↦ ∫ ω, f ⟨s,ω⟩ ∂μ) := by
  induction l with
  | nil => simp [rs]
  | cons s l ih =>
    have i : Integrable f (μ.map (Trial.mk s)) :=
      (integrable_map_measure hm.aestronglyMeasurable
        (section_meas s).aemeasurable).mpr (hi s)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨i.add_measure ih.1, ?_⟩
    rw [integral_add_measure i ih.1, ih.2,
      integral_map (section_meas s).aemeasurable hm.aestronglyMeasurable]
    simp [rs]

theorem mix_integral (l : List S) (ne : l ≠ []) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Trial S Ω → ℝ) (hm : Measurable f) (hi : ∀ s, Integrable (fun ω ↦ f ⟨s,ω⟩) μ) :
    Integrable f (mix l μ) ∧ (∫ z, f z ∂mix l μ) =
      ∫ ω, (rs l (fun s ↦ f ⟨s,ω⟩)) / (l.length:ℝ) ∂μ := by
  have h := sum_integral l μ f hm hi
  have e := rs_integral μ l (fun s ω ↦ f ⟨s,ω⟩) hi
  unfold mix
  refine ⟨h.1.smul_measure ?_, ?_⟩
  · have hp : 0 < l.length := List.length_pos_iff.mpr ne
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hp.ne')
  · rw [integral_smul_measure, h.2, integral_div, e.2, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

end C12.Matrix
