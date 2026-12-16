import LeafTesting.Marginal.PublicKey
namespace C12.Panels
open C12.Matrix Marginal

noncomputable def paperEnvelope (d T : ℕ) (s : Fin T → X) :=
  Real.sqrt (8*T*((exhaustion (cutoff T)).card:ℝ)*Real.log 2) +
  Real.sqrt (8*d*Real.log (Real.exp 1*T)*outsideCount T (exhaustion (cutoff T)) s)

theorem paper_le (d T : ℕ) (s : Fin T → X) : paperEnvelope d T s ≤ envelope d T s := by
  have h : ((exhaustion (cutoff T)).card:ℝ) ≤ cutoff T := Nat.cast_le.mpr (exhaustion_card _)
  exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (Real.log_nonneg (by norm_num)))) le_rfl

theorem key_paper {T : ℕ} (d : ℕ) (s t : Fin T → X) (e : key s = key t) :
    paperEnvelope d T s = paperEnvelope d T t := by
  exact congrArg (fun a => Real.sqrt (8*T*((exhaustion (cutoff T)).card:ℝ)*Real.log 2) + a)
    (add_left_cancel (key_envelope d s t e))

theorem panel_rate {T : ℕ} (d : ℕ) (s : Fin T → X) (l : List (X × Bool))
    (hl : l.map Prod.fst = List.ofFn s) :
    let F := exhaustion (cutoff T)
    let a := (inPart F l).length
    let m := (outPart F l).length
    Real.sqrt (8*a*(F.card:ℝ)*Real.log 2) +
      Real.sqrt (8*m*(d:ℝ)*Real.log (Real.exp 1*m)) ≤ paperEnvelope d T s := by
  intro F a m
  have len : l.length = T := by simpa using congrArg List.length hl
  have ha : (a:ℝ) ≤ T := Nat.cast_le.mpr ((in_len F l).trans_eq len)
  have hm : (m:ℝ) ≤ T := Nat.cast_le.mpr ((out_len F l).trans_eq len)
  unfold paperEnvelope
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) (Nat.cast_nonneg _))
      (Real.log_nonneg (by norm_num))
  · have eq : outsideCount T (exhaustion (cutoff T)) s = (m:ℝ) := (out_count T F s l hl).symm
    rw [eq]
    by_cases h : m = 0
    · simp [h]
    have mp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h
    have log_le := Real.log_le_log (mul_pos (Real.exp_pos 1) mp)
      (mul_le_mul_of_nonneg_left hm (Real.exp_pos 1).le)
    apply Real.sqrt_le_sqrt
    exact (mul_le_mul_of_nonneg_left log_le
      (show 0 ≤ 8*(m:ℝ)*d by positivity)).trans_eq (by ring)

end C12.Panels
