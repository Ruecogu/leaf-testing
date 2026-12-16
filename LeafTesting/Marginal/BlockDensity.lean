import LeafTesting.Marginal.MarginalValue
namespace C12.Marginal
open MeasureTheory C12.Matrix Params
open scoped ENNReal

private theorem count_hits (l : List Nat) (b : Nat → Bool) :
    Sampling.total l (fun c ↦ if b c then 1 else 0) = hits b l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases h : b c <;> simp [Sampling.total,hits,h] at ih ⊢ <;> omega

theorem block_density {N T k n : Nat} (hn : start ≤ N) (q : Qualifies N k n (tables N))
    (w : ENNReal) (hw : w ≤ 1) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (tw : (T:ℝ)*w.toReal = N) (i : Nat) (hi : i ∈ rows N) :
    (3:ℝ)*n ≤ 4*T*(w • muT N hn + (1-w) • ρ).real {x | predict (target hn i) x = true} := by
  let S := {x | predict (target hn i) x = true}
  have := mu_prob N hn
  have wf : w ≠ ∞ := ne_of_lt (lt_of_le_of_lt hw ENNReal.one_lt_top)
  have vf : 1-w ≠ ∞ := ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  have lower : w.toReal * (muT N hn).real S ≤ (w • muT N hn + (1-w) • ρ).real S := by
    rw [Measure.real, Measure.real, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top wf (measure_ne_top _ _)) (ENNReal.mul_ne_top vf (measure_ne_top _ _)),
      ENNReal.toReal_mul]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity))
  have h := density q i hi
  rw [cols,indices_length] at h
  have e : (muT N hn).real S = (hits (tables N i) (cols N) : ℝ) / (N:ℝ)^3 := by
    rw [← matches_table hn i hi (cols N) (fun _ h ↦ h), ← count_hits]
    exact mu_apply N hn (predict (target hn i))
  rw [e, ← mul_assoc, mul_assoc (4:ℝ), tw, ← mul_div_assoc]
  have np : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < start) hn
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (N:ℝ)^3)).mpr
  exact_mod_cast h

end C12.Marginal
