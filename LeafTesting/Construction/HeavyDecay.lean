import LeafTesting.Construction.EntropyDecay
import LeafTesting.Foundations.TailRatio
namespace C12.Original
open Params C12.Matrix

theorem heavy_decay {T k n : ℕ} (r : Ready T k n) (hk : 64 ≤ k) :
    let b : ℝ := 1/4^(2*k)
    (T:ℝ)/256 < (T:ℝ)^5*b^2 ∧
      ((n:ℝ)+1)*((T:ℝ)^3)^n*Real.exp (-2*(T:ℝ)^5*(3*b/4)^2) ≤ 1/(T:ℝ) := by
  intro b
  have tp : 0 < T := Nat.zero_lt_of_lt r.lo
  have t : (0:ℝ) < T := by exact_mod_cast tp
  have lb : (T:ℝ)/256 < (T:ℝ)^5*b^2 := by
    have q : ((4:ℝ)^(2*k))^2*T < 256*(T:ℝ)^5 := by
      exact_mod_cast tail_square T k tp r.hk r.lo
    unfold b
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by norm_num) (by positivity)]
    simpa only [mul_comm] using q
  refine ⟨lb,?_⟩
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_div (by norm_num) t.ne', Real.log_one]
  linarith only [entropy_decay r hk,lb,t]

end C12.Original
