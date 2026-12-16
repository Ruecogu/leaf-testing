import LeafTesting.Probability.SampleIID
import LeafTesting.LowerBound.RowAverage
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory
noncomputable section
namespace C12.Matrix
open Sampling Adaptive
variable {Ω I : Type} [MeasurableSpace Ω]

def rs (l : List I) (f : I → ℝ) := (l.map f).sum

theorem rs_cast (l : List I) (f : I → Nat) :
    rs l (fun i ↦ (f i : ℝ)) = (total l f : ℝ) := by
  induction l with
  | nil => simp [rs,total]
  | cons i l ih => simp [rs,total] at ih ⊢; exact ih

theorem rs_integral (μ : Measure Ω) (l : List I) (f : I → Ω → ℝ)
    (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω ↦ rs l (fun i ↦ f i ω)) μ ∧
    (∫ ω, rs l (fun i ↦ f i ω) ∂μ) = rs l (fun i ↦ ∫ ω, f i ω ∂μ) := by
  induction l with
  | nil => simp [rs]
  | cons i l ih =>
    have step (g : I → ℝ) : rs (i::l) g = g i + rs l g := by simp [rs]
    simp only [step]
    exact ⟨(h i).add ih.1, (integral_add (h i) ih.1).trans (by rw [ih.2])⟩

theorem total_int (μ : Measure Ω) (l : List I) (f : I → Ω → Nat)
    (h : ∀ i, Integrable (fun ω ↦ (f i ω : ℝ)) μ) :
    Integrable (fun ω ↦ (total l (fun i ↦ f i ω) : ℝ)) μ := by
  simpa only [rs_cast] using (rs_integral μ l (fun i ω ↦ (f i ω : ℝ)) h).1

theorem extract_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (l : List I) (ne : l ≠ [])
    (f : I → Ω → ℝ) (h : ∀ i, Integrable (f i) μ) (b : ℝ)
    (lower : ∀ ω, l.length * b ≤ rs l (fun i ↦ f i ω)) :
    ∃ i ∈ l, b ≤ ∫ ω, f i ω ∂μ := by
  have u := rs_integral μ l f h
  have v := integral_mono (integrable_const _) u.1 lower
  rw [u.2, integral_const] at v
  simp only [probReal_univ, one_smul] at v
  by_contra! bad
  suffices ∀ s : List I, s ≠ [] → (∀ i ∈ s, (∫ ω, f i ω ∂μ) < b) →
      rs s (fun i ↦ ∫ ω, f i ω ∂μ) < s.length * b from (not_lt_of_ge v) (this l ne bad)
  intro s
  induction s with
  | nil => simp
  | cons i l ih =>
    intro _ hs
    have a := hs i (by simp)
    have w : rs l (fun i ↦ ∫ ω, f i ω ∂μ) ≤ l.length * b := by
      by_cases e : l = []
      · simp [e,rs]
      exact (ih e (fun j hj ↦ hs j (List.mem_cons_of_mem i hj))).le
    simp only [rs,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at w ⊢
    linarith
end C12.Matrix
