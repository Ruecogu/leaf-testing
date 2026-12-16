import LeafTesting.LowerBound.RealRate
import LeafTesting.Construction.RectPower

namespace C12.Original
open Params C12.Matrix

private theorem n_large {T k n : ℕ} (r : Ready T k n) (hk : 64 ≤ k) : 576*k ≤ n := by
  by_contra! hn
  have a : 256*(n+1)^2 ≤ T*k := by
    calc
      _ ≤ 256*(576*k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
      _ = (256*576^2)*k^2 := by ring
      _ ≤ k^5*k^2 := Nat.mul_le_mul_right _
        (le_trans (by decide : 256*576^2 ≤ 64^5) (Nat.pow_le_pow_left hk 5))
      _ = k^6*k := by ring
      _ ≤ T*k := Nat.mul_le_mul_right _ ((sixth_le k hk).trans r.lo.le)
  exact (not_le.mpr r.fu) a

private theorem decay_aux {T k n : ℕ} (r : Ready T k n) (hk : 64 ≤ k)
    (z : ℝ) (hz : (n:ℝ) ≤ 32*z) :
    (T:ℝ)^5*Real.exp (-z) ≤ 1/(T:ℝ) := by
  have tp : (0:ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt r.lo)
  have l := Real.log_le_log tp (show (T:ℝ) ≤ 4^k by exact_mod_cast r.hi)
  rw [Real.log_pow] at l
  have nk : (576:ℝ)*k ≤ n := by exact_mod_cast n_large r hk
  have a : 6*Real.log T ≤ z := by
    linarith only [nk,l,hz,mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) (Nat.cast_nonneg (α := ℝ) k)]
  have b : (T:ℝ)^6 ≤ Real.exp z := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_pow,Real.log_exp]
    norm_num
    exact a
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) tp, one_mul]
  exact b

theorem density_decay {T k n : ℕ} (r : Ready T k n) (hk : 64 ≤ k)
    (p : ℝ) (fl : (n:ℝ) ≤ p*T) :
    (T:ℝ)^5*Real.exp (-p*T^3/32) ≤ 1/(T:ℝ) := by
  have t : (1:ℝ) ≤ T := by exact_mod_cast (Nat.zero_lt_of_lt r.lo)
  have a : (n:ℝ) ≤ p*T*T^2 := fl.trans (le_mul_of_one_le_right
    ((Nat.cast_nonneg n).trans fl) (one_le_pow₀ t))
  rw [neg_mul,neg_div]
  apply decay_aux r hk
  linarith only [a]

theorem list_decay {T k n : ℕ} (r : Ready T k n) (hk : 64 ≤ k)
    (p : ℝ) (fl : (n:ℝ) ≤ p*T) :
    (T:ℝ)^5*Real.exp (-p*T/24) ≤ 1/(T:ℝ) := by
  rw [neg_mul,neg_div]
  apply decay_aux r hk
  linarith only [fl, Nat.cast_nonneg (α := ℝ) n]

end C12.Original
