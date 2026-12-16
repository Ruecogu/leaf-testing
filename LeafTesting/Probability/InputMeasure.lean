import LeafTesting.Probability.Experiment
namespace C12.Matrix
open MeasureTheory Sampling
open scoped ENNReal

instance xMeas : MeasurableSpace X := ⊤

noncomputable def muT (T : Nat) (ht : start ≤ T) : Measure X :=
  ((T : ℝ≥0∞)^3)⁻¹ • ((cols T).map (fun c ↦ Measure.dirac (point ht c))).sum

private theorem dirac_count (T : Nat) (ht : start ≤ T) (cs : List Nat) (B : X → Bool) :
    ((cs.map (fun c ↦ Measure.dirac (point ht c))).sum : Measure X) {x | B x = true} =
      (total cs (fun c ↦ if B (point ht c) then 1 else 0) : ℝ≥0∞) := by
  have hm : MeasurableSet {x | B x = true} := trivial
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,add_apply,ih,Measure.dirac_apply' _ hm]
    cases h : B (point ht c) <;> simp [total, Set.indicator, h]

theorem mu_prob (T : Nat) (ht : start ≤ T) : IsProbabilityMeasure (muT T ht) := by
  constructor
  have tp : 0 < T := Nat.lt_of_lt_of_le (by decide : 0 < start) ht
  have hd := dirac_count T ht (cols T) (fun _ ↦ true)
  simp only [Set.ofPred_true, ↓reduceIte, total_const, cols, indices_length, Nat.mul_one,
    Nat.cast_pow] at hd
  rw [muT, smul_apply, smul_eq_mul, hd]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem mu_apply (T : Nat) (ht : start ≤ T) (B : X → Bool) :
    (muT T ht).real {x | B x = true} = inputP T ht B := by
  rw [Measure.real, muT, smul_apply, smul_eq_mul, dirac_count, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    inputP, div_eq_mul_inv, mul_comm]

end C12.Matrix
