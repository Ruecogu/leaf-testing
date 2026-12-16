import LeafTesting.Probing.ProbeModel
open MeasureTheory
namespace C12.Star
open C12.Matrix Probe Adaptive
variable {Ω : Type} [MeasurableSpace Ω]
theorem lift_mean (T : Nat) (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hi : Integrable f μ) :
    let P := mix (noises (List.range T)) μ
    Integrable (fun z => f z.coin) P ∧ (∫ z, f z.coin ∂P) = ∫ w, f w ∂μ := by
  let l := noises (List.range T)
  have hm : Measurable (Trial.coin : Trial Env Ω → Ω) := of_sections _ (fun _ => measurable_id)
  have eq : (mix l μ).map Trial.coin = μ := by
    ext s hs
    have e := mix_rect l (ne _) μ (fun _ => true) s hs
    have len : 0 < (l.length:ℝ) := by exact_mod_cast List.length_pos_of_ne_nil (ne (List.range T))
    simp only [ite_true,Sampling.total_const,Nat.mul_one, true_and, div_self len.ne',one_mul] at e
    rw [Measure.map_apply hm hs]
    let := mix_prob l (ne _) μ
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e
  have h : Integrable f ((mix l μ).map (Trial.coin : Trial Env Ω → Ω)) := by rwa [eq]
  exact ⟨(integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).mp h,
    (integral_map hm.aemeasurable h.aestronglyMeasurable).symm.trans (by rw [eq])⟩

theorem count_range (r : Nat → Bool) (T : Nat) :
    (hits r (List.range T):ℝ) = ∑ j ∈ Finset.range T, if r j then (1:ℝ) else 0 := by
  induction T with
  | zero => simp [hits]
  | succ T ih =>
    rw [Finset.sum_range_succ,← ih,List.range_succ]
    cases hr : r T <;> simp [hits,hr]
end C12.Star
