import LeafTesting.Marginal.GoodAverage
import LeafTesting.Marginal.BerValue

namespace C12.Matrix.Ber
open Params MeasureTheory Marginal Filter

theorem good_row_average {N k n T : ℕ} (hn : start ≤ N) (p : Ready N k n)
    (q : PaperOK N k n (tables N)) (s : Fin T → X)
    (hs : s ∉ collision N T ∪ lowRows hn T) (π : Protocol.Policy) :
    ((rows N).length:ℝ) * ((1-1/(N:ℝ))*(probParam N*N/4)) ≤
      rs (rows N) (fun i ↦ Elim.excess (List.range T) π
        (predict (target hn i) ∘ Elim.extendInput s)) := by
  have hc : s ∉ collision N T := fun h ↦ hs (.inl h)
  have hl : s ∉ lowRows hn T := fun h ↦ hs (.inr h)
  have nz : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := p.large; omega)
  refine le_trans ?_ (C12.Marginal.good_pool p π (fun i ↦ predict (target hn i) ∘ Elim.extendInput s) (good_hits hn p s hl) (projected hn q _ (outside hc)))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (good_rate p).2
    (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one nz |>.trans_eq (by norm_num))))
    (Nat.cast_nonneg _)

theorem good_mass {N T : ℕ} (hn : start ≤ N) (w : ENNReal) (hw : w ≤ 1)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (off : ρ {x : X | x.val.1 = N} = 0)
    (tw : (T:ℝ)*w.toReal = N) :
    let ν := w • muT N hn + (1-w) • ρ
    1/2 ≤ (Measure.pi (fun _ : Fin T ↦ ν)).real (collision N T ∪ lowRows hn T)ᶜ := by
  intro ν
  have pr := mu_prob N hn
  have prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν,add_comm w,tsub_add_cancel_of_le hw]
  rw [measureReal_compl (Set.to_countable _).measurableSet,probReal_univ]
  obtain ⟨a,b,c⟩ := bad_block hn w hw ρ off tw
  have large : (128:ℝ) ≤ N := by exact_mod_cast (show 128 ≤ N from le_trans (by decide) hn)
  have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<128) large
  have f := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<256)
    (show 256 ≤ 2*(N:ℝ) by linarith)
  unfold ν
  linarith only [a,b,c,e,f]

theorem exp_block {N T : ℕ} (hn : start ≤ N) (w : ENNReal) (hw : w ≤ 1)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (off : ρ {x : X | x.val.1 = N} = 0)
    (tw : (T:ℝ)*w.toReal = N) :
    127/16384 * block N ≤ V T (w • muT N hn + (1-w) • ρ) := by
  obtain ⟨k,n,p,_,q⟩ := selected N hn
  let ν := w • muT N hn + (1-w) • ρ
  have pr := mu_prob N hn
  have prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν,add_comm w,tsub_add_cancel_of_le hw]
  apply value_lower
  rintro _ ⟨Ω,ms,μ,prv,A,ha,rfl⟩
  let P := (Measure.pi (fun _ : Fin T ↦ ν)).prod μ
  let E := (collision N T ∪ lowRows hn T)ᶜ ×ˢ (Set.univ : Set Ω)
  have me : MeasurableSet E := (Set.to_countable _).measurableSet.prod MeasurableSet.univ
  have half : 1/2 ≤ P.real E := by
    simpa [P,E,Measure.real,Measure.prod_prod] using good_mass hn w hw ρ off tw
  let r := fun i (s : Fin T → X) ↦ predict (target hn i) ∘ Elim.extendInput s
  let F := fun i (z : (Fin T → X) × Ω) ↦ Elim.excess (List.range T) (act T A z.1 z.2) (r i z.1)
  have ne : rows N ≠ [] := List.ne_nil_of_length_pos (by
    rw [rows,indices_length]; exact Nat.pow_pos (by have := p.large; omega))
  have large : (128:ℝ) ≤ N := by exact_mod_cast (show 128 ≤ N from le_trans (by decide) hn)
  have fac : 127/128 ≤ 1-1/(N:ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<128) large]
  have bp : 0 ≤ probParam N*N/4 := by unfold probParam; positivity
  have nn := mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 127/128) fac) bp
  obtain ⟨i,_,est⟩ := select_good P (rows N) ne F
    (fun i ↦ Star.excess_int T (act T A) (fun s ↦ ha _) P (r i)) E me _ nn
    (fun i z ↦ (Star.excess_bounds _ _ _).1)
    (fun z hz ↦ good_row_average hn p q z.1 hz.1 _)
  refine ⟨target hn i,le_trans ?_ est⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right half nn)
  have b := mul_le_mul_of_nonneg_right fac bp
  rw [(good_rate p).1] at b ⊢
  linarith only [b]

end C12.Matrix.Ber
