import LeafTesting.Foundations.Decay
namespace C12.Matrix
open Params Sampling

private theorem reverse_bern (a b l : Nat) :
    a*(a+b)^l ≤ a*a^l + l*b*(a+b)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Nat.mul_le_mul_right a ih
    have j := Nat.mul_le_mul_left (l*b*(a+b)^l) (Nat.le_add_right a b)
    have k := Nat.mul_le_mul_left (b*(a+b)^l) (Nat.le_add_right a b)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.succ_mul, Nat.add_mul (l*b)]
    rw [Nat.add_mul] at h
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_right_comm a ((a+b)^l) b,
        Nat.mul_comm a b, Nat.mul_right_comm b a, ← Nat.mul_assoc a (a^l),
        ← Nat.mul_assoc (l*b), ← Nat.mul_assoc b]
    omega

private theorem block_cap {a b l : Nat} (ha : 0 < a) (small : 2*b*l ≤ a) :
    (a+b)^l ≤ 2*a^l := by
  have q := reverse_bern a b l
  have r := Nat.mul_le_mul_right ((a+b)^l) small
  rw [Nat.mul_assoc 2 b l, Nat.mul_comm b l, Nat.mul_assoc 2] at r
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [Nat.mul_left_comm a 2]
  omega

theorem power_cap {a b m j : Nat} (ha : 0 < a) (hj : 0 < j)
    (small : 2*b*(m+j) ≤ a*j) : (a+b)^m ≤ 2^j*a^m := by
  let l := m / j + 1
  have upper : l*j ≤ m+j := by
    unfold l
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self m j) j
  have lower : m ≤ l*j := by
    have r := Nat.mod_add_div m j
    have s := Nat.mod_lt m hj
    unfold l
    rw [Nat.succ_mul,Nat.mul_comm (m/j)]
    omega
  have sm : 2*b*l ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ hj
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ upper) small
  have step := Nat.pow_le_pow_left (block_cap ha sm) j
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at step
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := l*j-m) ha)
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le lower]
  refine Nat.le_trans ?_ step
  have e := Nat.mul_le_mul_left ((a+b)^m)
    (Nat.pow_le_pow_left (Nat.le_add_right a b) (l*j-m))
  rwa [← Nat.pow_add, Nat.add_sub_of_le lower] at e

theorem small_moment {T k n : Nat} (p : Ready T k n) (big : Huge T) (m : Nat)
    (hm : m ≤ n) : (T+126*n)^m ≤ 2^k*T^m := by
  have large := p.large
  apply power_cap (by omega) p.hk
  have h := eventual_growth T k n 4096 big p.hk p.lo p.fu
  have a := Nat.mul_le_mul_left n (by omega : 252*(m+k) ≤ 256*n)
  have b := p.fl
  rw [Nat.mul_left_comm n 252, Nat.mul_left_comm n 256, ← Nat.pow_two] at a
  rw [← Nat.mul_assoc 2, show 2*126 = 252 from rfl, Nat.mul_assoc]
  exact Nat.le_trans a b

end C12.Matrix
