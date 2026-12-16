import LeafTesting.Construction.TrialParams
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace C12.Original
open Filter

theorem entropy_little :
    Tendsto (fun T : ℕ => 10 * Real.sqrt T * (Real.log T * Real.sqrt (Real.log T)) / T)
      atTop (nhds 0) := by
  have h : Tendsto (fun x : ℝ ↦ Real.log x ^ (3:ℕ) / x) atTop (nhds 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have n : Tendsto (fun T : ℕ ↦ Real.log T ^ (3:ℕ) / T) atTop (nhds 0) :=
    h.comp tendsto_natCast_atTop_atTop
  have l := n.sqrt.const_mul 10
  rw [Real.sqrt_zero,mul_zero] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with T ht
  have tp : (1:ℝ) < T := by exact_mod_cast ht
  have lp := Real.log_pos tp
  have q : Real.sqrt (Real.log T ^ (3:ℕ) / T) =
      Real.sqrt T * (Real.log T * Real.sqrt (Real.log T)) / T := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt lp.le,Real.sq_sqrt (by positivity)]
    field_simp
  rw [q]
  ring

end C12.Original
