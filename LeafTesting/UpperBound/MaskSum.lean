import LeafTesting.UpperBound.SharpCount
namespace C12.Upper
open Dim

private theorem pascal_choose (T j : ℕ) : pascal T j = T.choose j := by
  induction T generalizing j with
  | zero => cases j <;> simp [pascal]
  | succ T ih =>
    cases j with
    | zero => simp [pascal]
    | succ j => rw [pascal,ih,ih,Nat.choose_succ_succ]

theorem mask_sum (T d : ℕ) :
    (masks T d).length = ∑ j ∈ Finset.range (d+1), T.choose j := by
  rw [length_masks]
  induction d with
  | zero => simp [binomSum,pascal_choose]
  | succ d ih => rw [Finset.sum_range_succ,binomSum,ih,pascal_choose]

theorem mask_scale (T d : ℕ) (hd : 1 ≤ d) (hdt : d ≤ T) :
    let z := (d:ℝ)/T
    z^d*((masks T d).length:ℝ) ≤ (1+z)^T ∧ (1+z)^T ≤ Real.exp d := by
  have tp : (0:ℝ) < T := by exact_mod_cast hd.trans hdt
  intro z
  constructor
  · have h : (T:ℝ)^T * (d:ℝ)^d * (masks T d).length ≤ ((d:ℝ)+T)^T * (T:ℝ)^d := by
      exact_mod_cast masks_scaled d T hdt T d
    have eq : 1 + z = ((d:ℝ)+T)/T := by unfold z; field_simp; ring
    rw [eq,div_pow]
    rw [div_pow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  · have e : (T:ℝ)*z = d := by unfold z; field_simp
    calc
      _ ≤ (Real.exp z)^T := pow_le_pow_left₀ (by unfold z; positivity)
        (by rw [add_comm]; exact Real.add_one_le_exp z) T
      _ = _ := by rw [← Real.exp_natCast_mul,e]

end C12.Upper
