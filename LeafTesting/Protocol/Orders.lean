import LeafTesting.UpperBound.CorMain
import LeafTesting.Marginal.ScaleLimit

namespace C12.Matrix
open Filter Regret

theorem regret_orders :
    ∀ᶠ T : ℕ in atTop, ∀ m : Regret.Mode,
      (127:ℝ)/16384 * Marginal.scale T ≤ value m T ∧
        value m T ≤ 15 * Marginal.scale T := by
  obtain ⟨d,_,du,_,b⟩ := cor_main
  filter_upwards [eventually_ge_atTop start, eventually_gt_atTop (1:ℕ)] with T ht h
  obtain ⟨lo,l,o,up⟩ := b T ht
  have tp : (1:ℝ) < T := by exact_mod_cast h
  have lp := Real.log_pos tp
  have sp : 0 ≤ Marginal.scale T := Real.sqrt_nonneg _
  have sq : (Marginal.scale T)^2 = (T:ℝ)*Real.log T := Real.sq_sqrt (by positivity)
  let k := ⌈Real.logb 4 (T:ℝ)⌉₊
  have lk : Real.log T ≤ 4*k := by
    have f := Real.log_pos (by norm_num : (1:ℝ)<4)
    have c : Real.log T / Real.log 4 ≤ (k:ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ f] at c
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg (α := ℝ) k)]
  have low : Marginal.scale T ≤ 2*Real.sqrt ((T:ℝ)*k) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left lk (Nat.cast_nonneg T)]
  have high : Real.sqrt ((d:ℝ)*T*Real.log T) ≤ 5*Marginal.scale T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num; omega) (by positivity)
  have L : (127:ℝ)/16384 * Marginal.scale T ≤ value .pool T := by
    unfold k at low
    linarith only [lo,low]
  have U : value .online T ≤ 15*Marginal.scale T := by linarith only [high,up]
  intro m
  cases m with
  | pool => exact ⟨L,l.trans (o.trans U)⟩
  | list => exact ⟨L.trans l,o.trans U⟩
  | online => exact ⟨L.trans (l.trans o),U⟩

theorem k_over_pT :
    Tendsto (fun T : ℕ ↦ (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ) /
      (Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ))/16)) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have st := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ),
    st.eventually (eventually_gt_atTop (1024/ε^2))] with T ht hs
  have tp : (1:ℝ) < T := by exact_mod_cast ht
  have t : (0:ℝ) < T := by linarith
  let k := ⌈Real.logb 4 (T:ℝ)⌉₊
  have l4 : 3/4 ≤ Real.log 4 := by
    have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4⁻¹)
    rw [Real.log_inv] at u
    linarith
  have f : 0 < Real.log 4 := by linarith
  have p : 0 < Real.logb 4 (T:ℝ) := div_pos (Real.log_pos tp) f
  have kp : (0:ℝ) < k := p.trans_le (Nat.le_ceil _)
  have ku : (k:ℝ) < 4*Real.sqrt T := by
    have c : (k:ℝ) < Real.log T / Real.log 4 + 1 := Nat.ceil_lt_add_one p.le
    have g := (lt_div_iff₀ f).mp (sub_lt_iff_lt_add.mpr c)
    have a := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr t)
    rw [Real.log_sqrt t.le] at a
    have kp1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from Nat.ceil_pos.mpr p)
    linarith [mul_le_mul_of_nonneg_left l4 (sub_nonneg.mpr kp1), Real.sqrt_nonneg (T:ℝ)]
  have v := (div_lt_iff₀ (sq_pos_of_pos he)).mp
    (show 1024/ε^2 < Real.sqrt (T:ℝ) from hs)
  have small : 256*(k:ℝ) < ε^2*T := by
    have z := mul_lt_mul_of_pos_right v (Real.sqrt_pos.mpr t)
    rw [mul_comm _ (ε^2),mul_assoc,← pow_two,Real.sq_sqrt t.le] at z
    linarith only [ku,z]
  change dist ((k:ℝ)/(Real.sqrt ((T:ℝ)*k)/16)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  have q : (k:ℝ)^2 < (ε*(Real.sqrt ((T:ℝ)*k)/16))^2 := by
    rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_lt_mul_of_pos_right small kp]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) q

end C12.Matrix
