import LeafTesting.Construction.IndexUnion
import LeafTesting.Probability.UniformCollision
import LeafTesting.Construction.ExactDensity
import LeafTesting.Probability.PairCollision
import LeafTesting.Marginal.BlockAtom
import LeafTesting.Construction.TrialParams
namespace C12.Marginal
open C12.Matrix Original MeasureTheory
noncomputable section
def probParam (N : ℕ) := Real.sqrt ((⌈Real.logb 4 (N:ℝ)⌉₊:ℝ)/N)/16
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

theorem bad_uniform (T : ℕ) (ht : start ≤ T) :
    let a := (T.choose 2 : ℝ)/(T:ℝ)^3
    let b := (T:ℝ)^5*Real.exp (-probParam T*T/24)
    (Measure.pi (fun _ : Fin T => muT T ht)).real
      ({s | ¬ Function.Injective s} ∪ lowRows ht T) ≤ a+b ∧
      a ≤ 1/(2*(T:ℝ)) ∧ b ≤ 1/(T:ℝ) := by
  have pr := mu_prob T ht
  obtain ⟨c,d⟩ := uniform_collision T ht
  obtain ⟨r,hk,_,_,_,fl,_⟩ := trial_params T ht
  exact ⟨(measureReal_union_le _ _).trans (add_le_add c (all_rows ht _ (uniform_density ht))),
    d,list_decay r hk _ fl⟩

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
end
end C12.Marginal
