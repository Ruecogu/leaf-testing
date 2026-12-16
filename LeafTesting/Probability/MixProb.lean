import LeafTesting.Probability.Joint
namespace C12.Matrix
open MeasureTheory Sampling
open scoped ENNReal

variable {S Ω : Type} [MeasurableSpace Ω]

private theorem sum_rect (l : List S) (μ : Measure Ω) (B : S → Bool)
    (E : Set Ω) (hE : MeasurableSet E) :
    ((l.map (fun s ↦ μ.map (Trial.mk s))).sum : Measure (Trial S Ω))
      {z | B z.sample = true ∧ z.coin ∈ E} =
      (total l (fun s ↦ if B s then 1 else 0) : ℝ≥0∞) * μ E := by
  have hm : MeasurableSet {z : Trial S Ω | B z.sample = true ∧ z.coin ∈ E} := by
    intro s
    cases h : B s <;> simp [h, hE]
  induction l with
  | nil => simp [total]
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, add_apply, ih, Measure.map_apply (section_meas s) hm]
    cases h : B s <;> simp [Set.preimage, h, total, add_mul]

theorem mix_prob (l : List S) (ne : l ≠ []) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (mix l μ) := by
  constructor
  have hn : 0 < l.length := List.length_pos_of_ne_nil ne
  have h := sum_rect l μ (fun _ ↦ true) Set.univ MeasurableSet.univ
  simp [total_const] at h
  rw [mix, smul_apply, smul_eq_mul, h]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem mix_rect (l : List S) (ne : l ≠ []) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : S → Bool) (E : Set Ω) (hE : MeasurableSet E) :
    (mix l μ).real {z | B z.sample = true ∧ z.coin ∈ E} =
      ((total l (fun s ↦ if B s then 1 else 0) : ℝ) / (l.length : ℝ)) * μ.real E := by
  obtain ⟨s, t, rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [Measure.real, mix, smul_apply, smul_eq_mul, sum_rect (s :: t) μ B E hE, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Measure.real, div_eq_mul_inv, ← mul_assoc, mul_comm (((s :: t).length : ℝ)⁻¹)]

end C12.Matrix
