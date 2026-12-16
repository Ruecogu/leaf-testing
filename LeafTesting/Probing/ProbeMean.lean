import LeafTesting.Probing.ProbeModel
open MeasureTheory
noncomputable section
namespace C12.Probe
open Protocol C12.Matrix

variable {I : Type} [Fintype I]
theorem reference_mean {S : Type} (l : List S) (pos : l ≠ [])
    (w : I → ℝ) (g : I → S → ℝ) (b : ℝ)
    (bounds : ∀ s, ∑ i, w i * g i s ≤ b) :
    ∑ i, w i * (rs l (g i) / (l.length:ℝ)) ≤ b := by
  have h : ∀ u : List S, ∑ i, w i * rs u (g i) ≤ u.length * b := by
    intro u
    induction u with
    | nil => simp [rs]
    | cons a u ih =>
      simp only [rs,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,
        List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ih ⊢
      rw [add_comm ((u.length : ℝ)*b)]
      exact add_le_add (bounds a) ih
  have hp : 0 < (l.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr pos
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_iff₀ hp,mul_comm b]
  exact h l

theorem prob_mean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : I → ℝ) (g : I → Ω → ℝ) (b : ℝ)
    (ig : ∀ i, Integrable (g i) μ) (bounds : ∀ ω, ∑ i, w i * g i ω ≤ b) :
    ∑ i, w i * (∫ ω, g i ω ∂μ) ≤ b := by
  have h (i : I) (_ : i ∈ Finset.univ) : Integrable (fun ω ↦ w i * g i ω) μ :=
    (ig i).const_mul _
  have t := integral_mono (integrable_finsetSum _ h) (integrable_const b) bounds
  rw [integral_finsetSum _ h, integral_const, probReal_univ, one_smul] at t
  simpa only [integral_const_mul] using t
end C12.Probe
