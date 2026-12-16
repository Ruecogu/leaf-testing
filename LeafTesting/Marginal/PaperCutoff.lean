import LeafTesting.Marginal.TailMass
namespace C12.Marginal
open C12.Matrix MeasureTheory Filter

noncomputable def cutoff (T : ℕ) := ⌈Real.sqrt (Real.log (Real.exp 1*T))⌉₊

private theorem sqrt_log_top :
    Tendsto (fun T : ℕ ↦ Real.sqrt (Real.log T)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem cutoff_bounds (T : ℕ) (ht : 0 < T) (hs : 1 ≤ Real.sqrt (Real.log T)) :
    Real.sqrt (Real.log T) ≤ (cutoff T : ℝ) ∧
    (cutoff T : ℝ) ≤ 3*Real.sqrt (Real.log T) := by
  unfold cutoff
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
  constructor
  · exact (Real.sqrt_le_sqrt (by linarith : Real.log T ≤ 1+Real.log T)).trans (Nat.le_ceil _)
  · have nn := Real.log_nonneg (show (1:ℝ) ≤ T by exact_mod_cast ht)
    have b : Real.sqrt (1+Real.log T) ≤ 2*Real.sqrt (Real.log T) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow,Real.sq_sqrt nn]
      nlinarith only [hs,Real.sq_sqrt nn]
    have c := Nat.ceil_lt_add_one (Real.sqrt_nonneg (1+Real.log T))
    linarith only [b,c,hs]

theorem cutoff_top : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_gt_atTop 0, sqrt_log_top.eventually (eventually_ge_atTop 1),
    sqrt_log_top.eventually (eventually_ge_atTop (m:ℝ))] with T ht hs hm
  exact Nat.cast_le.mp (hm.trans (cutoff_bounds T ht hs).1)

theorem cutoff_small : Tendsto (fun T : ℕ ↦ (cutoff T:ℝ)/Real.log T) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop 1, sqrt_log_top.eventually (eventually_ge_atTop 1),
    sqrt_log_top.eventually (eventually_gt_atTop (3/ε))] with T ht hs hu
  have pos := Real.log_pos (show (1:ℝ) < T by exact_mod_cast ht)
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ pos]
  apply lt_of_le_of_lt (cutoff_bounds T (by omega) hs).2
  have a := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hu) (Real.sqrt_pos.mpr pos)
  rw [mul_right_comm, ← pow_two,Real.sq_sqrt pos.le,mul_comm _ ε] at a
  exact a

theorem cutoff_tail (ν : Measure X) [IsProbabilityMeasure ν] :
    Tendsto (fun T ↦ ν.real ((exhaustion (cutoff T) : Set X)ᶜ)) atTop (nhds 0) :=
  (tail_mass ν).comp cutoff_top

end C12.Marginal
