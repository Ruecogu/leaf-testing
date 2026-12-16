import LeafTesting.UpperBound.Grid

namespace C12.Upper

theorem grid_rate (T : Nat) (ht : 0 < T) (γ a : ℝ) (hg : 0 < γ) (gu : γ < 1)
    (ha : 0 ≤ a) (au : a ≤ 1) :
    cut T γ a ≤ T ∧ a ≤ rate T γ a ∧ γ ≤ rate T γ a ∧ rate T γ a ≤ 1 ∧
      rate T γ a - a ≤ γ + 1/(T:ℝ) := by
  let b := (1-γ)*a+γ
  have tp : (0:ℝ) < T := by exact_mod_cast ht
  have ab : a ≤ b := by unfold b; linarith [mul_nonneg hg.le (sub_nonneg.mpr au)]
  have gb : γ ≤ b := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr gu.le) ha)
  have bu : b ≤ 1 := by unfold b; linarith [mul_nonneg (sub_nonneg.mpr gu.le) (sub_nonneg.mpr au)]
  have c : cut T γ a ≤ T := Nat.ceil_le.mpr (mul_le_of_le_one_left tp.le bu)
  have br : b ≤ rate T γ a := (le_div_iff₀ tp).mpr (Nat.le_ceil (b*T))
  refine ⟨c, ab.trans br, gb.trans br, (div_le_iff₀ tp).mpr ?_, ?_⟩
  · rw [one_mul]
    exact_mod_cast c
  · have h : (cut T γ a : ℝ) < b*T+1 :=
      Nat.ceil_lt_add_one (mul_nonneg (hg.le.trans gb) tp.le)
    have u : rate T γ a ≤ b + 1/(T:ℝ) := by
      apply (div_le_iff₀ tp).mpr
      rw [add_mul, div_mul_cancel₀ _ tp.ne']
      exact h.le
    unfold b at u
    linarith [mul_nonneg hg.le ha]

end C12.Upper
