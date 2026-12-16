import LeafTesting.Marginal.BlockDensity
import LeafTesting.Construction.PaperTable

namespace C12.Marginal
open MeasureTheory C12.Matrix
open scoped ENNReal

private theorem marked_sum (l : List Nat) (b : Nat → Bool) :
    Sampling.total l (fun c ↦ if b c then 1 else 0) = hits b l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases h : b c <;> simp [Sampling.total,hits,h] at ih ⊢ <;> omega

theorem uniform_density_prob {N : Nat} (hn : start ≤ N) (i : Nat) (hi : i ∈ rows N) :
    let p := Real.sqrt ((⌈Real.logb 4 (N:ℝ)⌉₊:ℝ)/N)/16
    3*p ≤ 4*(muT N hn).real {x | predict (target hn i) x = true} := by
  intro p
  have np : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < start) hn
  have h : 3*p*(N:ℝ)^3/4 ≤ (hits (tables N i) (cols N):ℝ) := (lem_table N hn).1 i hi
  have e : (muT N hn).real {x | predict (target hn i) x = true} =
      (hits (tables N i) (cols N) : ℝ) / (N:ℝ)^3 := by
    rw [← matches_table hn i hi (cols N) (fun _ h ↦ h), ← marked_sum]
    exact mu_apply N hn (predict (target hn i))
  rw [e, ← mul_div_assoc (4:ℝ)]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (N:ℝ)^3)).mpr
  linarith only [h]

theorem uniform_density {N : Nat} (hn : start ≤ N) (i : Nat) (hi : i ∈ rows N) :
    let p := Real.sqrt ((⌈Real.logb 4 (N:ℝ)⌉₊:ℝ)/N)/16
    3*(p*N) ≤ 4*N*(muT N hn).real {x | predict (target hn i) x = true} := by
  intro p
  rw [← mul_assoc,mul_right_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (uniform_density_prob hn i hi) (Nat.cast_nonneg _)

theorem exact_density {N T : Nat} (hn : start ≤ N)
    (w : ENNReal) (hw : w ≤ 1) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (tw : (T:ℝ)*w.toReal = N) (i : Nat) (hi : i ∈ rows N) :
    let p := Real.sqrt ((⌈Real.logb 4 (N:ℝ)⌉₊:ℝ)/N)/16
    3*(p*N) ≤ 4*T*(w • muT N hn + (1-w) • ρ).real {x | predict (target hn i) x = true} := by
  intro p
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
  rw [← mul_assoc (4*(T:ℝ)), mul_assoc (4:ℝ), tw]
  exact uniform_density hn i hi

end C12.Marginal
