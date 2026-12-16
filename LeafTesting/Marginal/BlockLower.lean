import LeafTesting.Marginal.BlockAverage
import LeafTesting.Marginal.BlockAtom
import LeafTesting.Marginal.BlockDensity
namespace C12.Marginal
open C12.Matrix Params MeasureTheory Filter

theorem eq_block {N T : Nat} (hn : start ≤ N) (w : ENNReal) (hw : w ≤ 1)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (off : ρ {x : X | x.val.1 = N} = 0)
    (tw : (T:ℝ)*w.toReal = N) :
    127/16384 * block N ≤ V T (w • muT N hn + (1-w) • ρ) := by
  obtain ⟨k,n,p,_,q⟩ := selected N hn
  have big : 128 ≤ n := by
    have kbig : 32 ≤ k := by
      by_contra! e
      have g := p.hi.trans (Nat.pow_le_pow_right (by decide : 0 < 4) (show k ≤ 31 by omega))
      exact (by decide : ¬start ≤ 4^31) (hn.trans g)
    have := p.size
    omega
  let ν := w • muT N hn + (1-w) • ρ
  have pr := mu_prob N hn
  have prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν,add_comm w,tsub_add_cancel_of_le hw]
  exact block_average hn p q big ν (collision_bound N T hn ν w.toReal tw
    (block_atom hn w hw ρ off)) (block_density hn q w hw ρ tw)

theorem all_blocks : BlockBound := by
  intro N T hn j hj ρ pr off e
  subst T
  have le : Star.weight (j-1) ≤ 1 := by
    unfold Star.weight
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  exact eq_block hn _ le ρ off (block_weight N j hj)

theorem marginal_lower (r : ℕ → ℝ) (hr : ∀ T : ℕ, 0 < T → 0 < r T)
    (little : Tendsto (fun T ↦ r T / scale T) atTop (nhds 0)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∃ t : Nat → Nat, StrictMono t ∧
      Tendsto (fun j => V (t j) μ / r (t j)) atTop atTop :=
  subsequence all_blocks r hr little

end C12.Marginal
