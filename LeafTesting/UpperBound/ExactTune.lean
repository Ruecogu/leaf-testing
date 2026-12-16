import LeafTesting.UpperBound.Experts
namespace C12.Experts

theorem exact_tune (T N : Nat) (ht : 0 < T) (hn : 2 ≤ N) (hu : N ≤ 2^T) :
    let γ := Real.sqrt (Real.log N / (2*T))
    0 < γ ∧ γ ≤ 1 ∧ Real.log N / γ + 2*γ*T = Real.sqrt (8*T*Real.log N) := by
  intro γ
  have tp : 0 < (T:ℝ) := by exact_mod_cast ht
  have np : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have lp := Real.log_pos np
  have gp : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨gp,?_,?_⟩
  · have e := Real.log_le_log (by linarith : 0 < (N:ℝ))
      (show (N:ℝ) ≤ (2:ℝ)^T by exact_mod_cast hu)
    rw [Real.log_pow] at e
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)) tp.le
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith only [tp,h,e]
  · have eq : γ^2*(2*T) = Real.log N := by
      unfold γ
      rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
    have d : Real.log N / γ = 2*γ*T := by
      apply (div_eq_iff gp.ne').mpr
      rw [← eq]
      ring
    rw [d, ← eq]
    symm
    have sq : 8*(T:ℝ)*(γ^2*(2*T)) = (2*γ*T + 2*γ*T)^2 := by ring
    rw [sq,Real.sqrt_sq (by positivity)]

theorem countable_tune (T : Nat) (ht : 0 < T) (p : ℝ) (hp : 0 < p) :
    let γ := 1/Real.sqrt T
    0 < γ ∧ γ ≤ 1 ∧ (0-Real.log p)/γ+2*γ*T = (2+Real.log (1/p))*Real.sqrt T := by
  intro γ
  have tp : (1:ℝ) ≤ T := by exact_mod_cast ht
  have sp : 0 < Real.sqrt T := by positivity
  refine ⟨by unfold γ; positivity,(div_le_iff₀ sp).mpr ?_,?_⟩
  · simpa using Real.sqrt_le_sqrt tp
  · rw [Real.log_div one_ne_zero hp.ne',Real.log_one]
    have eq : γ*T = Real.sqrt T := by
      change 1/Real.sqrt T * T = _
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff sp.ne', ← sq, Real.sq_sqrt (by positivity)]
    rw [mul_assoc 2 γ,eq]
    unfold γ
    rw [div_div_eq_mul_div,div_one]
    ring

end C12.Experts
