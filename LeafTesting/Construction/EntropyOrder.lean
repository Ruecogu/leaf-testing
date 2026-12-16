import LeafTesting.Construction.TrialParams
namespace C12.Original
open C12.Matrix Params Filter Asymptotics

theorem entropy_order {T k n : ℕ} (r : Ready T k n) (hk : 64 ≤ k) :
    Real.log ((n:ℝ)+1)+n*Real.log ((T:ℝ)^3) ≤
      10 * Real.sqrt T * (Real.log T * Real.sqrt (Real.log T)) := by
  have l4 : 1 ≤ Real.log 4 := by
    have q := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at q
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have lk : (k:ℝ)-1 ≤ Real.log T := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < 4^(k-1))
      (show (4:ℝ)^(k-1) ≤ T by exact_mod_cast r.lo.le)
    rw [Real.log_pow] at h
    have q := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (k-1)) l4).trans h
    rwa [Nat.cast_sub r.hk,Nat.cast_one] at q
  have kp : (64:ℝ) ≤ k := by exact_mod_cast hk
  have lp : 1 ≤ Real.log T := by linarith only [lk,kp]
  have k2 : (k:ℝ) ≤ 2*Real.log T := by linarith only [lk,lp]
  have hl : 0 ≤ Real.log T := by linarith only [lp]
  have root : (n:ℝ) ≤ Real.sqrt T * Real.sqrt (Real.log T) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hl]
    have f : 256*(n:ℝ)^2 ≤ T*k := by exact_mod_cast r.fl
    linarith only [sq_nonneg (n:ℝ),f,mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg (α := ℝ) T)]
  have ln := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
  have b := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) lp
  rw [Real.log_pow,Nat.cast_ofNat]
  linarith only [ln,b,mul_le_mul_of_nonneg_right root hl,Nat.cast_nonneg (α := ℝ) n]

theorem entropy_bigO :
    (fun T : ℕ ↦
      let k := ⌈Real.logb 4 (T:ℝ)⌉₊
      let n := ⌊Real.sqrt ((k:ℝ)/T)/16*T⌋₊
      Real.log ((n:ℝ)+1)+n*Real.log ((T:ℝ)^3)) =O[atTop]
      (fun T : ℕ ↦ Real.sqrt T * (Real.log T * Real.sqrt (Real.log T))) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  filter_upwards [eventually_ge_atTop start] with T ht
  obtain ⟨r,hk,_⟩ := trial_params T ht
  have t : (1:ℝ) ≤ T := by exact_mod_cast (le_trans (by decide : 1 ≤ start) ht)
  have a := entropy_order r hk
  have b (n : ℕ) : 0 ≤ Real.log ((n:ℝ)+1)+n*Real.log ((T:ℝ)^3) :=
    add_nonneg (Real.log_nonneg (by simp)) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (one_le_pow₀ t)))
  dsimp only
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (b _)]
  rw [mul_assoc] at a
  exact a.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end C12.Original
