import LeafTesting.LowerBound.PoolTheorem
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace C12.Star

def weight (i : Nat) := ENNReal.ofReal ((1/2:ℝ)^(i+1))

theorem weight_sum : ∑' i, weight i = 1 := by
  have h : HasSum (fun i : Nat ↦ (1/2:ℝ)^(i+1)) 1 := by
    have a := hasSum_geometric_two.mul_right (1/2)
    norm_num at a
    simpa [pow_succ] using a
  unfold weight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) h.summable, h.tsum_eq,
    ENNReal.ofReal_one]

variable {X : Type} [MeasurableSpace X]

def geomMix (ν : Nat → Measure X) := Measure.sum (fun i ↦ weight i • ν i)

instance geomMix_prob (ν : Nat → Measure X) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (geomMix ν) := by
  constructor
  simp [geomMix, Measure.sum_apply, weight_sum]

def geom : Measure Nat := geomMix (fun j ↦ Measure.dirac j)

instance geom_prob : IsProbabilityMeasure geom := by unfold geom; infer_instance

theorem geom_point (j : Nat) : geom.real {j} = (1/2:ℝ)^(j+1) := by
  rw [Measure.real,geom,geomMix,Measure.sum_apply_of_countable,tsum_eq_single j]
  · simp [weight]
  · intro i hi
    simp [hi]

theorem geom_split (ν : Nat → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (j : Nat) :
    ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
      geomMix ν = weight j • ν j + (1 - weight j) • ρ := by
  let R := Measure.sum (fun i ↦ if i = j then 0 else weight i • ν i)
  have split : geomMix ν = weight j • ν j + R := by
    ext s hs
    rw [geomMix,Measure.sum_apply _ hs, tsum_eq_add_tsum_ite j, add_apply]
    unfold R
    rw [Measure.sum_apply _ hs]
    congr 1
    apply tsum_congr
    intro i
    split <;> simp
  have small : weight j < 1 := by
    unfold weight
    apply ENNReal.ofReal_lt_one.mpr
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
  have a := congrArg (fun m : Measure X ↦ m Set.univ) split
  simp only [measure_univ,add_apply,smul_apply,smul_eq_mul,mul_one] at a
  have mass : R Set.univ = 1 - weight j := by
    rw [a,add_comm,ENNReal.add_sub_cancel_right (ne_top_of_lt small)]
  have nz : (1 - weight j : ℝ≥0∞) ≠ 0 := ne_of_gt (tsub_pos_of_lt small)
  have fin : (1 - weight j : ℝ≥0∞) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  refine ⟨(1 - weight j)⁻¹ • R, ⟨?_⟩, ?_⟩
  · rw [smul_apply, smul_eq_mul, mass, ENNReal.inv_mul_cancel nz fin]
  · rw [smul_smul, ENNReal.mul_inv_cancel nz fin, one_smul, split]

end C12.Star
