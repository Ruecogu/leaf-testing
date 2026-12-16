import LeafTesting.UpperBound.Grid
namespace C12.Upper
open C12.Matrix

private theorem rs_nn (M : List Mask) (w : Wts) (hw : ∀ j, 0 < w j) : 0 ≤ rs M w := by
  induction M with
  | nil => simp [rs]
  | cons j M ih => exact add_nonneg (hw j).le ih

variable (M : List Mask) (i : Mask) (hi : i ∈ M) (w : Wts) (hw : ∀ j, 0 < w j)
include hi hw

private theorem weight_le : w i ≤ rs M w := by
  induction M with
  | nil => simp at hi
  | cons j M ih =>
    change w i ≤ w j + rs M w
    rcases List.mem_cons.mp hi with h | h
    · subst j; exact le_add_of_nonneg_right (rs_nn M w hw)
    · exact (ih h).trans (le_add_of_nonneg_left (hw j).le)

theorem pot_nonneg : 0 ≤ pot M i w :=
  sub_nonneg.mpr (Real.log_le_log (hw i) (weight_le M i hi w hw))

theorem share_bounds (b : Tips) : 0 ≤ share M w b ∧ share M w b ≤ 1 := by
  have pos := (hw i).trans_le (weight_le M i hi w hw)
  have h : ∀ L : List Mask, 0 ≤ rs L (fun j ↦ w j * digit (b j)) ∧
      rs L (fun j ↦ w j * digit (b j)) ≤ rs L w := by
    intro L
    induction L with
    | nil => simp [rs]
    | cons j L ih =>
      have hd : 0 ≤ w j * digit (b j) ∧ w j * digit (b j) ≤ w j := by
        cases b j <;> simp [digit, (hw j).le]
      exact ⟨add_nonneg hd.1 ih.1, add_le_add hd.2 ih.2⟩
  exact ⟨div_nonneg (h M).1 pos.le, (div_le_one pos).mpr (h M).2⟩

theorem pot_step (b : Tips) (z : ℝ) :
    pot M i (update w b z) = pot M i w +
      (Real.log (1+share M w b*(Real.exp z-1)) - digit (b i)*z) := by
  have pos := (hw i).trans_le (weight_le M i hi w hw)
  have upd : ∀ j, 0 < update w b z j := fun j ↦ mul_pos (hw j) (Real.exp_pos _)
  have pos' := (upd i).trans_le (weight_le M i hi _ upd)
  have aux : ∀ L : List Mask, rs L (update w b z) =
      rs L w + rs L (fun j ↦ w j * digit (b j)) * (Real.exp z - 1) := by
    intro L
    induction L with
    | nil => simp [rs]
    | cons j L ih =>
      simp only [rs, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      change w j * Real.exp (digit (b j)*z) + _ = _
      cases b j <;> simp [digit] <;> ring
  have ratio : 1+share M w b*(Real.exp z-1) = rs M (update w b z) / rs M w := by
    rw [aux, share]
    field_simp
  rw [pot, pot, ratio, Real.log_div pos'.ne' pos.ne']
  change _ - Real.log (w i * Real.exp (digit (b i)*z)) = _
  rw [Real.log_mul (hw i).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

omit hi hw in
theorem pot_init (M : List Mask) (i : Mask) :
    pot M i (fun _ ↦ 1) = Real.log (M.length:ℝ) := by
  have h : rs M (fun _ ↦ 1) = (M.length : ℝ) := by
    induction M with
    | nil => simp [rs]
    | cons j M ih => simp [rs, add_comm] at ih ⊢
  simp [pot,h]

end C12.Upper
