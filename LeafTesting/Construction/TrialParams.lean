import LeafTesting.Construction.DensityDecay
namespace C12.Original
open Params C12.Matrix
theorem trial_params (T : ℕ) (ht : start ≤ T) :
    let k := ⌈Real.logb 4 (T:ℝ)⌉₊
    let p := Real.sqrt ((k:ℝ)/T)/16
    let n := ⌊p*T⌋₊
    Ready T k n ∧ 64 ≤ k ∧ 0 ≤ p ∧ p ≤ 1 ∧ p^2 = k/(256*(T:ℝ)) ∧
      (n:ℝ) ≤ p*T ∧ 256*n*p ≤ k := by
  unfold start at ht
  obtain ⟨k,n,r⟩ := ready_exists T (by omega)
  have hk : 64 ≤ k := Nat.le_of_not_gt fun h =>
    (Nat.pow_lt_pow_right (by decide : 1 < 4) h).not_ge (ht.trans r.hi)
  have tp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  dsimp only
  rw [real_k r]
  let p := Real.sqrt ((k:ℝ)/T)/16
  have hp : 0 ≤ p := by unfold p; positivity
  have sq : p^2 = k/(256*(T:ℝ)) := by
    unfold p
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have eq : 256 * p^2 * T = k := by rw [sq]; field_simp
  have kt : k ≤ T := (Nat.le_self_pow (by decide : 6 ≠ 0) k).trans
    ((sixth_le k hk).trans r.lo.le)
  have hi : p ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq,one_pow,div_le_iff₀ (by positivity)]
    linarith [show (k:ℝ) ≤ T by exact_mod_cast kt]
  have fl : 256*(n:ℝ)^2 ≤ (T:ℝ)*k := by exact_mod_cast r.fl
  have fu : (T:ℝ)*k < 256*((n:ℝ)+1)^2 := by exact_mod_cast r.fu
  have eq' : 256*(p*T)^2 = (T:ℝ)*k := by rw [← eq]; ring
  have a : (n:ℝ) ≤ p*T := le_of_sq_le_sq (by linarith) (by positivity)
  have b : p*T < (n:ℝ)+1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
  rw [Nat.floor_eq_iff (by positivity) |>.mpr (show (n:ℝ) ≤ p*T ∧ p*T < (n:ℝ)+1 from ⟨a,b⟩)]
  exact ⟨r,hk,hp,hi,sq,a,by change 256*n*p ≤ (k:ℝ); linarith only [eq,mul_le_mul_of_nonneg_right a hp]⟩
end C12.Original
