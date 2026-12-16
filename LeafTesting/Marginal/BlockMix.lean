import LeafTesting.Pointwise.Geometric
import LeafTesting.Marginal.MarginalScale

namespace C12.Marginal
open MeasureTheory C12.Matrix C12.Star
open scoped ENNReal

theorem mu_off_block (T L : ℕ) (ht : start ≤ T) (hne : T ≠ L) :
    muT T ht {x : X | x.val.1 = L} = 0 := by
  have hm : MeasurableSet {x : X | x.val.1 = L} := trivial
  have aux (cs : List Nat) :
      ((cs.map (fun c ↦ Measure.dirac (point ht c))).sum : Measure X) {x | x.val.1 = L} = 0 := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.map_cons,List.sum_cons,add_apply,ih,Measure.dirac_apply' _ hm]
      have hp : (point ht c).val.1 = T := by unfold point; split <;> rfl
      simp [Set.indicator,hp,hne]
  rw [muT,smul_apply,aux,smul_zero]

theorem block_weight (N j : ℕ) (hj : 1 ≤ j) :
    ((2^j*N : ℕ) : ℝ) * (Star.weight (j-1)).toReal = N := by
  rw [Star.weight, Nat.sub_add_cancel hj, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  rw [mul_comm _ (N:ℝ),mul_assoc,← mul_pow]
  norm_num

theorem block_mix (N : ℕ → ℕ) (mono : StrictMono N) (h : ∀ j, start ≤ N j) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ j ≥ 1, ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
        ρ {x : X | x.val.1 = N j} = 0 ∧
        μ = Star.weight (j-1) • muT (N j) (h j) + (1-Star.weight (j-1)) • ρ ∧
        ((2^j*N j : ℕ) : ℝ) * (Star.weight (j-1)).toReal = N j := by
  let ν := fun i : ℕ ↦ muT (N (i+1)) (h (i+1))
  have prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ mu_prob _ _
  refine ⟨geomMix ν,geomMix_prob ν,?_⟩
  intro j hj
  cases j with
  | zero => omega
  | succ i =>
    obtain ⟨ρ,hρ,hs⟩ := geom_split ν i
    refine ⟨ρ,hρ,?_,hs,block_weight _ _ hj⟩
    let S := {x : X | x.val.1 = N (i+1)}
    have hm : MeasurableSet S := trivial
    have a : geomMix ν S = (Star.weight i • ν i) S := by
      rw [geomMix,Measure.sum_apply _ hm,tsum_eq_single i]
      intro k hk
      rw [smul_apply, show ν k S = 0 from
        mu_off_block _ _ _ (mono.injective.ne (Nat.succ_ne_succ_iff.mpr hk)),smul_zero]
    have small : Star.weight i < 1 := by
      apply ENNReal.ofReal_lt_one.mpr
      exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
    have fin : (Star.weight i • ν i) S ≠ ∞ := by
      rw [← a]
      exact measure_ne_top _ _
    have hz : (1-Star.weight i) * ρ S = 0 := by
      apply (ENNReal.add_right_inj fin).mp
      rw [add_zero]
      conv_rhs => rw [← a,hs,add_apply,smul_apply,smul_eq_mul]
      simp only [smul_apply,smul_eq_mul]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (tsub_pos_of_lt small))

end C12.Marginal
