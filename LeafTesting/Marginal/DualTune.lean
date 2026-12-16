import LeafTesting.Marginal.Dual
namespace C12.Dual
open MeasureTheory C12.Matrix Dim Filter

-- Same finite scaling estimate as in UpperRate.
private theorem log_masks (T d : Nat) (ht : 1 ≤ T) :
    Real.log ((masks T d).length : ℝ) ≤ 1 + d * Real.log T := by
  have t : (0:ℝ) < T := by exact_mod_cast ht
  have m : (0:ℝ) < (masks T d).length := by exact_mod_cast masks_pos T d
  have b : (T:ℝ)^T * (masks T d).length ≤ (1+(T:ℝ))^T * T^d := by
    have a := masks_scaled 1 T ht T d
    simp only [one_pow, Nat.mul_one] at a
    exact_mod_cast a
  have e := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at e
  have r := Real.log_le_sub_one_of_pos (show 0 < (1+(T:ℝ))/T by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at r
  have q := mul_le_mul_of_nonneg_right r t.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ t.ne'] at q
  linarith

private theorem tune_bound (t s a L A B p ε : ℝ) (ht : 0 < t) (hs : 0 < s)
    (ha : 0 < a) (sq : s^2 = t*L) (hA : A*a^2 ≤ L) (hB : B ≤ 21*L)
    (hp : p*a^2 ≤ 1) (sa : a ≤ s) (ae : 27 ≤ ε*a) :
    A/(s/(t*a)) + B/(s*a/t) + t*(2*(s/(t*a)) + 1/t + 2*(s*a/t)*p) ≤ ε*s := by
  have u : A/(s/(t*a)) ≤ s/a := by
    field_simp
    linarith only [sq, mul_le_mul_of_nonneg_left hA ht.le]
  have v : B/(s*a/t) ≤ 21*s/a := by
    field_simp
    linarith only [sq, mul_le_mul_of_nonneg_left hB ht.le]
  have w : t*(2*(s/(t*a)) + 1/t + 2*(s*a/t)*p) ≤ 5*s/a := by
    field_simp
    linarith only [sa, mul_le_mul_of_nonneg_left hp hs.le]
  have z : 27*s/a ≤ ε*s := by
    rw [div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right ae hs.le]
  refine (add_le_add (add_le_add u v) w).trans (le_trans ?_ z)
  rw [← add_div, ← add_div]
  exact le_of_eq (by ring)

theorem dual_tune (ν : Measure X) [IsProbabilityMeasure ν] (d : Nat) (hd : 1 ≤ d)
    (hu : d ≤ 20) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset X, ∀ᶠ T : Nat in atTop, ∃ g : Bool → ℝ, (∀ u, 0 < g u) ∧
      (∀ u, g u < 1) ∧ Real.log ((headMasks F).length:ℝ)/g false +
      Real.log ((Dim.masks T d).length:ℝ)/g true +
      T*(2*g false + 1/(T:ℝ) + 2*g true*ν.real ((F:Set X)ᶜ)) ≤ ε * Marginal.scale T := by
  let a := 1+27/ε
  have ha : 0 < a := by unfold a; positivity
  have a1 : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ae : 27 ≤ ε*a := by
    unfold a
    rw [mul_add, mul_div_cancel₀ _ he.ne']
    linarith
  obtain ⟨F,hF⟩ := Marginal.finite_tail ν (1/a^2) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hF
  refine ⟨F,?_⟩
  let A := Real.log ((headMasks F).length:ℝ)
  have ltend : Tendsto (fun T : ℕ ↦ Real.log (T:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tend : Tendsto (fun T : ℕ ↦ (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop d,ltend.eventually (eventually_ge_atTop 1),
    ltend.eventually (eventually_ge_atTop (A*a^2)),tend.eventually (eventually_ge_atTop (a^2)),
    tend.eventually (eventually_gt_atTop (2*a^2*Real.log (2*a^2)))] with T td l hA ta tl
  have ht : 1 ≤ T := hd.trans td
  have tp : (0:ℝ) < T := by exact_mod_cast ht
  have lp : 0 < Real.log T := lt_of_lt_of_le (by norm_num) l
  let s := Marginal.scale T
  have sp : 0 < s := Real.sqrt_pos.mpr (mul_pos tp lp)
  have sq : s^2 = (T:ℝ)*Real.log T := Real.sq_sqrt (by positivity)
  have sa : a ≤ s := by
    have z : a^2 ≤ s^2 := by rw [sq]; exact ta.trans (le_mul_of_one_le_right tp.le l)
    nlinarith
  have small : s*a < T := by
    have q := Real.log_le_sub_one_of_pos (show 0 < (T:ℝ)/(2*a^2) by positivity)
    rw [Real.log_div tp.ne' (by positivity)] at q
    have q' := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 2*a^2)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at q'
    have ub : Real.log T * a^2 < T := by linarith only [q',tl,sq_nonneg a]
    have z : (s*a)^2 < (T:ℝ)^2 := by
      rw [mul_pow,sq]
      linarith only [mul_lt_mul_of_pos_left ub tp]
    nlinarith only [z,tp]
  refine ⟨fun u ↦ if u then s*a/T else s/(T*a),?_,?_,?_⟩
  · intro u; dsimp only; split <;> positivity
  · intro u
    dsimp only
    split
    · exact (div_lt_one tp).mpr small
    · exact (div_lt_one (by positivity)).mpr
        (((le_mul_of_one_le_right sp.le a1).trans_lt small).trans_le
          (le_mul_of_one_le_right tp.le a1))
  have hB : Real.log ((masks T d).length:ℝ) ≤ 21*Real.log T := by
    have du : (d:ℝ) ≤ 20 := by exact_mod_cast hu
    linarith only [l, log_masks T d ht,mul_le_mul_of_nonneg_right du lp.le]
  exact tune_bound _ _ _ _ _ _ _ _ tp sp ha sq hA hB hF.le sa ae

end C12.Dual
