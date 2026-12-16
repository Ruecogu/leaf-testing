import LeafTesting.Marginal.BadList
import LeafTesting.Marginal.BerProjection
import LeafTesting.Probability.FixedMean
import LeafTesting.Probability.NoiseLift
namespace C12.Matrix.Ber
open Marginal Original MeasureTheory
noncomputable section
def lowRows {N : ℕ} (hn : start ≤ N) (T : ℕ) : Set (Fin T → X) :=
  {s | ∃ i ∈ rows N, countE (fun a : Bool => a = true)
    (fun j => predict (target hn i) (s j)) < probParam N*N/2}

theorem all_rows {N T : ℕ} (hn : start ≤ N) (ν : Measure X) [IsProbabilityMeasure ν]
    (h : ∀ i ∈ rows N, 3*(probParam N*N) ≤ 4*T*ν.real {x | predict (target hn i) x = true}) :
    (Measure.pi (fun _ : Fin T => ν)).real (lowRows hn T) ≤
      (N:ℝ)^5*Real.exp (-probParam N*N/24) := by
  rw [neg_mul]
  exact index_union (Measure.pi (fun _ : Fin T => ν)) N
    (fun i => {s | countE (fun a : Bool => a = true)
      (fun j => predict (target hn i) (s j)) < probParam N*N/2}) _
    (fun i hi => row_low ν T (predict (target hn i)) (probParam N*N) (h i hi))


theorem bad_block {N T : ℕ} (hn : start ≤ N) (w : ENNReal) (hw : w ≤ 1)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (off : ρ {x : X | x.val.1 = N} = 0)
    (tw : (T:ℝ)*w.toReal = N) :
    let ν := w • muT N hn + (1-w) • ρ
    let a := (T.choose 2 : ℝ)*w.toReal^2/(N:ℝ)^3
    let b := (N:ℝ)^5*Real.exp (-probParam N*N/24)
    (Measure.pi (fun _ : Fin T => ν)).real (collision N T ∪ lowRows hn T) ≤ a+b ∧
      a ≤ 1/(2*(N:ℝ)) ∧ b ≤ 1/(N:ℝ) := by
  intro ν a b
  have pr := mu_prob N hn
  have prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν,add_comm w,tsub_add_cancel_of_le hw]
  obtain ⟨c,d⟩ := collision_sharp N T hn ν w.toReal tw (block_atom hn w hw ρ off)
  obtain ⟨r,hk,_,_,_,fl,_⟩ := trial_params N hn
  exact ⟨(measureReal_union_le _ _).trans (add_le_add c (all_rows hn ν (exact_density hn w hw ρ tw))),
    d,list_decay r hk _ fl⟩

theorem good_hits {N k n T : ℕ} (hn : start ≤ N) (p : Params.Ready N k n)
    (s : Fin T → X) (ok : s ∉ lowRows hn T) (i : ℕ) (hi : i ∈ rows N) :
    n ≤ 2*hits (predict (target hn i) ∘ Elim.extendInput s) (List.range T) := by
  have bound : probParam N*N/2 ≤ countE (fun a : Bool ↦ a = true)
      (fun j ↦ predict (target hn i) (s j)) :=
    le_of_not_gt (fun lt ↦ ok ⟨i,hi,lt⟩)
  have eq : (hits (predict (target hn i) ∘ Elim.extendInput s) (List.range T) : ℝ) =
      countE (fun a : Bool ↦ a = true) (fun j ↦ predict (target hn i) (s j)) := by
    rw [Star.count_range,← Fin.sum_univ_eq_sum_range]
    unfold countE
    apply Finset.sum_congr rfl
    intro j _
    cases e : predict (target hn i) (s j) <;> simp [Elim.extendInput,e]
  rw [← eq] at bound
  have fl : (n:ℝ) ≤ probParam N*N := by
    unfold probParam
    rw [real_k p]
    have u : 256*(n:ℝ)^2 ≤ (N:ℝ)*k := by exact_mod_cast p.fl
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [u,(fixed_balance p).2.2]
  exact_mod_cast (show (n:ℝ) ≤ 2*(hits (predict (target hn i) ∘ Elim.extendInput s)
    (List.range T):ℝ) by linarith only [fl,bound])

end
end C12.Matrix.Ber
