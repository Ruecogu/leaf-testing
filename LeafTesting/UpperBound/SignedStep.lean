import LeafTesting.LowerBound.PoolTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace C12.Upper

theorem signed_step (γ w r b y δ : ℝ) (hg : 0 < γ) (gw : 0 ≤ w) (wr : w ≤ r)
    (gr : γ ≤ r) (ru : r ≤ 1) (slack : r-w ≤ γ+δ) (hy : |y| ≤ 1) :
    γ*((b-r)*y) + r*(Real.log (1+w*(Real.exp (γ*y/r)-1)) - b*(γ*y/r)) ≤ γ*(2*γ+δ) := by
  have hr := lt_of_lt_of_le hg gr
  let z := γ*y/r
  have hz : r*z = γ*y := by unfold z; field_simp
  have hy' : |γ*y| ≤ γ := by
    rw [abs_mul, abs_of_pos hg]
    simpa using mul_le_mul_of_nonneg_left hy hg.le
  have small : |z| ≤ 1 := by
    rw [show z = γ*y/r from rfl, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    exact hy'.trans gr
  have arg : 0 < 1+w*(Real.exp z-1) := by
    rcases gw.eq_or_lt with hw | hw
    · simp [← hw]
    · linarith [mul_pos hw (Real.exp_pos z)]
  have hl : Real.log (1+w*(Real.exp z-1)) ≤ w*(z+z^2) := by
    have he : Real.exp z - 1 ≤ z+z^2 := by
      linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le small)).2]
    linarith [Real.log_le_sub_one_of_pos arg, mul_le_mul_of_nonneg_left he gw]
  have quad : r*w*z^2 ≤ γ^2 := by
    calc
      _ ≤ r*r*z^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wr hr.le) (sq_nonneg z)
      _ = |γ*y|^2 := by rw [sq_abs, ← hz]; ring
      _ ≤ γ^2 := pow_le_pow_left₀ (abs_nonneg _) hy' _
  have lin : (w-r)*(γ*y) ≤ γ*(γ+δ) := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hy').1 (sub_nonneg.mpr wr),
      mul_le_mul_of_nonneg_left slack hg.le]
  change γ*((b-r)*y) + r*(Real.log (1+w*(Real.exp z-1)) - b*z) ≤ _
  linarith only [quad, lin, mul_le_mul_of_nonneg_left hl hr.le,
    congrArg (fun t => (w-b)*t) hz]

end C12.Upper
