import LeafTesting.LowerBound.RowAverage
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace C12.Matrix
open Params

theorem real_k {T k n : Nat} (p : Ready T k n) :
    ⌈Real.logb 4 (T : ℝ)⌉₊ = k := by
  have e := Real.natCeil_logb_natCast 4 T
  norm_num only [Nat.cast_ofNat] at e
  rw [e]
  apply Nat.le_antisymm (Nat.clog_le_of_le_pow p.hi)
  have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr p.lo
  omega

theorem real_rate {T k n : Nat} (p : Ready T k n) :
    (127:ℝ)/16384 * Real.sqrt ((T:ℝ)*k) ≤ 127*((n:ℝ)+1)/1024 := by
  have h : (T:ℝ)*k < 256*((n:ℝ)+1)^2 := by exact_mod_cast p.fu
  have hs : Real.sqrt ((T:ℝ)*k) ≤ 16*((n:ℝ)+1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ _ := h.le
      _ = _ := by ring
  linarith only [hs]

end C12.Matrix
