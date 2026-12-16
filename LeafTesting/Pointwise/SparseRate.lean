import LeafTesting.LowerBound.RealRate

namespace C12.Matrix
open Filter Topology

private theorem sparse_aux (C : ℝ) (m : ℕ → ℕ)
    (hm : Tendsto (fun T ↦ (m T : ℝ) / Real.log T) atTop (𝓝 0)) :
    ∀ᶠ T : ℕ in atTop, C * Real.sqrt ((m T : ℝ)*T) <
      (127:ℝ)/16384 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) := by
  let c := (127:ℝ)/16384
  have hc : 0 < c := by unfold c; positivity
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h : Tendsto (fun T ↦ C^2*((m T : ℝ)/Real.log T)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hm.const_mul (C^2)
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < c^2/Real.log 4 by positivity)),
    eventually_gt_atTop (1:ℕ)] with T hs ht
  have t : (1:ℝ) < T := by exact_mod_cast ht
  have tp : (0:ℝ) < T := by linarith
  have lt : 0 < Real.log T := Real.log_pos t
  change C^2*((m T : ℝ)/Real.log T) < c^2/Real.log 4 at hs
  rw [← mul_div_assoc, div_lt_iff₀ lt] at hs
  let k := (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)
  have u : C^2*(m T : ℝ) < c^2*k := by
    calc
      _ < _ := hs
      _ = c^2 * Real.logb 4 T := by rw [Real.logb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _)
  have sq : (C * Real.sqrt ((m T : ℝ)*T))^2 < (c * Real.sqrt ((T:ℝ)*k))^2 := by
    have kp : 0 ≤ k := Nat.cast_nonneg _
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_lt_mul_of_pos_right u tp
  change _ < c * Real.sqrt ((T:ℝ)*k)
  by_contra! ge
  exact (not_le_of_gt sq) (pow_le_pow_left₀ (by positivity) ge 2)

theorem sparse_rate (m : ℕ → ℕ)
    (hm : Tendsto (fun T ↦ (m T : ℝ) / Real.log T) atTop (𝓝 0)) :
    ∀ᶠ T : ℕ in atTop, (5:ℝ)/3 * Real.sqrt ((m T : ℝ)*T) <
      (127:ℝ)/16384 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) :=
  sparse_aux _ m hm

theorem fixed_rate (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, C * Real.sqrt (T:ℝ) <
      (127:ℝ)/16384 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) := by
  have l : Tendsto (fun T : ℕ ↦ Real.log (T:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [Nat.cast_one,one_mul] using sparse_aux C (fun _ ↦ 1) (by
    simp only [Nat.cast_one,one_div]
    exact l.inv_tendsto_atTop)

end C12.Matrix
