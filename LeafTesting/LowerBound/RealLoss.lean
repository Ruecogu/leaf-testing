import LeafTesting.Probability.VisibleFibers
import LeafTesting.LowerBound.RowAverage
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace C12.Matrix
open Params Protocol MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

def LegalRandom (rule : Ω → List Nat → Policy) : Prop :=
  ∀ l, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (fun ω ↦ rule ω l)

theorem cost_measurable (T : Nat) (ht : start ≤ T) (rule : Ω → List Nat → Policy)
    (hr : LegalRandom rule) (i : Nat) (l : List Nat) (e : Adaptive.Env) :
    Measurable (fun ω ↦ (cost T ht (rule ω) i l e : ℝ)) := by
  have ops : EventOps (fun p : Ω → Prop ↦ MeasurableSet {ω | p ω}) :=
    ⟨MeasurableSet.univ, MeasurableSet.empty, fun ha hb ↦ ha.inter hb, fun ha hb ↦ ha.union hb⟩
  intro s _
  exact learner_preimage ops (fun ω ↦ rule ω l) (hr l)
    (marks ht i ∘ Sampling.atPos l) e (List.range T).length [] (List.range T)
    (fun n ↦ (n : ℝ) ∈ s)

theorem cost_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Nat)
    (ht : start ≤ T) (rule : Ω → List Nat → Policy) (hr : LegalRandom rule)
    (i : Nat) (l : List Nat) (e : Adaptive.Env) :
    Integrable (fun ω ↦ (cost T ht (rule ω) i l e : ℝ)) μ := by
  refine (integrable_const (μ := μ) (T : ℝ)).mono'
    (cost_measurable T ht rule hr i l e).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro ω
  have h : cost T ht (rule ω) i l e ≤ (List.range T).length :=
    learner_le_fuel (rule ω l) (marks ht i ∘ Sampling.atPos l) e _ [] (List.range T)
  rw [List.length_range] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr h

end C12.Matrix
