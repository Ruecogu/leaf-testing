import LeafTesting.LowerBound.BernoulliStatement
import LeafTesting.Marginal.Projection
import LeafTesting.Marginal.BlockDensity

namespace C12.Matrix.Ber
open Params Indexed Dim MeasureTheory
open scoped ENNReal

private theorem project_hits {N : Nat} (hn : start ≤ N) (x : Nat → X)
    (i : Nat) (hi : i ∈ rows N) (s : List Nat) :
    hits (predict (target hn i) ∘ x) s =
      hits (tables N i) ((s.filter fun p ↦ decide ((x p).val.1 = N)).map fun p ↦ (x p).val.2) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have e : predict (target hn i) (x p) =
        (if N = (x p).val.1 then tables N i (x p).val.2 else false) := by
      simp [predict, target, hi, evaluate, family, Dim.block]
    by_cases b : (x p).val.1 = N
    · cases c : tables N i (x p).val.2 <;>
        simp [hits,e,b,c] at ih ⊢ <;> exact ih
    · simp [hits,e,b,Ne.symm b] at ih ⊢
      exact ih

theorem projected {N k n T : Nat} (hn : start ≤ N) (q : PaperOK N k n (tables N))
    (x : Nat → X) (inj : ∀ a < T, ∀ b < T, (x a).val.1 = N → x a = x b → a = b)
    (s : List Nat) (len : s.length ≤ n) (nd : s.Nodup) (sub : s ⊆ List.range T) :
    4^(2*k)*rowTail (rows N) (fun _ => 1) (fun i => predict (target hn i) ∘ x) k s ≤ N^5 := by
  let ps := s.filter fun p ↦ decide ((x p).val.1 = N)
  let cs := ps.map fun p ↦ (x p).val.2
  have mem {p : Nat} (h : p ∈ ps) : p < T ∧ (x p).val.1 = N := by
    obtain ⟨a,b⟩ := List.mem_filter.mp h
    exact ⟨List.mem_range.mp (sub a),of_decide_eq_true b⟩
  have ns : cs.Nodup := by
    apply List.Nodup.map_on _ (nd.filter _)
    intro a ha b hb eq
    exact inj a (mem ha).1 b (mem hb).1 (mem ha).2
      (Subtype.ext (Prod.ext ((mem ha).2.trans (mem hb).2.symm) eq))
  have ls : cs.length ≤ n := by
    unfold cs ps
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans len
  have ss : cs ⊆ cols N := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    apply (mem_indices _ _).mpr
    have h : 1 ≤ (x p).val.2 ∧ (x p).val.2 ≤ (x p).val.1^3 := (x p).property.2
    rwa [(mem hp).2] at h
  apply Nat.le_trans _ (q.tail cs ls ns ss)
  apply Nat.mul_le_mul_left
  apply weighted_mono
  intro i hi
  simp [indicator,project_hits hn x i hi s,cs,ps]


private theorem count_hits (l : List Nat) (b : Nat → Bool) :
    Sampling.total l (fun c ↦ if b c then 1 else 0) = hits b l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases h : b c <;> simp [Sampling.total,hits,h] at ih ⊢ <;> omega


private theorem density_transfer {N T : Nat} (hn : start ≤ N)
    (w : ENNReal) (hw : w ≤ 1) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (tw : (T:ℝ)*w.toReal = N) (i : Nat) :
    4*N*(muT N hn).real {x | predict (target hn i) x = true} ≤
      4*T*(w • muT N hn + (1-w) • ρ).real {x | predict (target hn i) x = true} := by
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
  rw [← mul_assoc (4*(T:ℝ)), mul_assoc (4:ℝ) (T:ℝ) w.toReal, tw]

theorem block_density {N T k n : Nat} (hn : start ≤ N) (q : PaperOK N k n (tables N))
    (w : ENNReal) (hw : w ≤ 1) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (tw : (T:ℝ)*w.toReal = N) (i : Nat) (hi : i ∈ rows N) :
    (3:ℝ)*n ≤ 4*T*(w • muT N hn + (1-w) • ρ).real {x | predict (target hn i) x = true} := by
  refine le_trans ?_ (density_transfer hn w hw ρ tw i)
  let S := {x | predict (target hn i) x = true}
  have h := q.density i hi
  rw [cols,indices_length] at h
  have e : (muT N hn).real S = (hits (tables N i) (cols N) : ℝ) / (N:ℝ)^3 := by
    rw [← matches_table hn i hi (cols N) (fun _ h ↦ h), ← count_hits]
    exact mu_apply N hn (predict (target hn i))
  rw [e, ← mul_div_assoc]
  have np : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < start) hn
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (N:ℝ)^3)).mpr
  exact_mod_cast h


theorem uniform_density_prob {N : Nat} (hn : start ≤ N) (i : Nat) (hi : i ∈ rows N) :
    let p := Real.sqrt ((⌈Real.logb 4 (N:ℝ)⌉₊:ℝ)/N)/16
    3*p ≤ 4*(muT N hn).real {x | predict (target hn i) x = true} := by
  intro p
  have np : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < start) hn
  have h : 3*p*(N:ℝ)^3/4 ≤ (hits (tables N i) (cols N):ℝ) := (lem_table N hn).1 i hi
  have e : (muT N hn).real {x | predict (target hn i) x = true} =
      (hits (tables N i) (cols N) : ℝ) / (N:ℝ)^3 := by
    rw [← matches_table hn i hi (cols N) (fun _ h ↦ h), ← count_hits]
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
  exact (uniform_density hn i hi).trans (density_transfer hn w hw ρ tw i)

end C12.Matrix.Ber
