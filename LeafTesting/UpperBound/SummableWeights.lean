import LeafTesting.UpperBound.Experts
namespace C12.Experts
open Upper
variable {I : Type}

theorem weights (w : I → ℝ) (hw : Good w) (i : I) (b : I → Bool) (z : ℝ) :
    0 ≤ potential w i ∧ 0 ≤ fraction w b ∧ fraction w b ≤ 1 ∧ Good (nextW w b z) ∧
    potential (nextW w b z) i = potential w i +
      (Real.log (1+fraction w b*(Real.exp z-1))-digit (b i)*z) := by
  have le := hw.2.le_tsum i (fun j _ ↦ (hw.1 j).le)
  have pos := (hw.1 i).trans_le le
  let f := fun j ↦ w j * digit (b j)
  have hf (j : I) : 0 ≤ f j ∧ f j ≤ w j := by
    unfold f
    cases b j <;> simp [digit, (hw.1 j).le]
  have sf : Summable f := Summable.of_nonneg_of_le (fun j ↦ (hf j).1) (fun j ↦ (hf j).2) hw.2
  have step : nextW w b z = fun j ↦ w j + f j * (Real.exp z - 1) := by
    funext j
    unfold nextW f
    cases b j <;> simp [digit]
    ring
  have sn : Summable (nextW w b z) := by
    rw [step]
    exact hw.2.add (sf.mul_right _)
  have pn (j : I) : 0 < nextW w b z j := mul_pos (hw.1 j) (Real.exp_pos _)
  refine ⟨sub_nonneg.mpr (Real.log_le_log (hw.1 i) le),
    div_nonneg (tsum_nonneg (fun j ↦ (hf j).1)) pos.le,
    (div_le_one pos).mpr (sf.tsum_le_tsum (fun j ↦ (hf j).2) hw.2), ⟨pn,sn⟩, ?_⟩
  have pos' := (pn i).trans_le (sn.le_tsum i (fun j _ ↦ (pn j).le))
  have ratio : 1+fraction w b*(Real.exp z-1) = (∑' j, nextW w b z j) / (∑' j, w j) := by
    rw [step, hw.2.tsum_add (sf.mul_right _), tsum_mul_right, fraction]
    unfold f
    field_simp
  rw [potential, potential, ratio, Real.log_div pos'.ne' pos.ne']
  change _ - Real.log (w i * Real.exp (digit (b i)*z)) = _
  rw [Real.log_mul (hw.1 i).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

end C12.Experts
