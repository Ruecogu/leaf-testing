import LeafTesting.Foundations.Decay

namespace C12.Matrix
open Params Sampling

private theorem dense_block {T n s : Nat} (hs : 0 < s) (nt : 1024*n ≤ T) (ht : 0 < T)
    (sn : s ≤ 9*n*T^2) : 23*(2*T-2*n) ≤ 250*(T^3/s*(2*n)) := by
  let b := T^3/s
  have lt : T^3 < (b+1)*s := by
    have h := Nat.mod_add_div (T^3) s
    have e := Nat.mod_lt (T^3) hs
    rw [Nat.succ_mul, Nat.mul_comm b s]
    unfold b
    omega
  have q := Nat.le_trans (Nat.le_of_lt lt) (Nat.mul_le_mul_left (b+1) sn)
  have u : T ≤ 9*((b+1)*n) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ht : 0 < T^2)
    calc
      _ = T^3 := by rw [Nat.pow_succ T 2, Nat.mul_comm]
      _ ≤ _ := q
      _ = _ := by ac_rfl
  rw [Nat.succ_mul b n] at u
  change 23*(2*T-2*n) ≤ 250*(b*(2*n))
  rw [Nat.mul_left_comm b 2 n]
  omega

theorem dense_moment {T k n : Nat} (p : Ready T k n) (big : Huge T) :
    2^(n*T^2+(10*k+2))*(2*T-2*n)^(T^3) ≤ (2*T)^(T^3) := by
  obtain ⟨hn,_,nt⟩ := sizes p big
  have hk := p.hk
  have gk := eventual_growth T k n 4096 big p.hk p.lo p.fu
  have ht : 0 < T := by omega
  let g := n*T^2+(10*k+2)
  let s := 8*g
  let b := T^3/s
  let a := 2*T-2*n
  have hs : 0 < s := by unfold s g; omega
  have sn : s ≤ 9*n*T^2 := by
    have nn := Nat.mul_le_mul_left n (Nat.pow_pos ht : 1 ≤ T^2)
    rw [Nat.mul_one] at nn
    rw [Nat.mul_assoc]
    unfold s g
    omega
  have h := eighth a (2*n) b (by unfold a; omega) (dense_block hs nt ht sn)
  rw [show a+2*n = 2*T by unfold a; omega] at h
  have q := Nat.pow_le_pow_left h g
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at q
  have le : b*s ≤ T^3 := Nat.div_mul_le_self (T^3) s
  have y := Nat.mul_le_mul q (Nat.pow_le_pow_left (Nat.sub_le (2*T) (2*n)) (T^3-b*s))
  change 2^g*a^(b*s)*a^(T^3-b*s) ≤ (2*T)^(b*s)*(2*T)^(T^3-b*s) at y
  rwa [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le le] at y

theorem density_square {T k n r : Nat} (p : Ready T k n) (big : Huge T) (h : n*T^2 < r) :
    9*(T*k)*(T^2)^2 ≤ 4096*r^2 := by
  have g := eventual_growth T k n 4096 big p.hk p.lo p.fu
  have hk := p.hk
  have z := Nat.pow_le_pow_left (by omega : 3*(n+1) ≤ 4*n) 2
  rw [Nat.mul_pow, Nat.mul_pow] at z
  have f := p.fu
  have q : 9*(T*k) ≤ 4096*n^2 := by omega
  calc
    _ ≤ 4096*n^2*(T^2)^2 := Nat.mul_le_mul_right _ q
    _ = 4096*(n*T^2)^2 := by rw [Nat.mul_assoc, Nat.mul_pow n]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt h) 2)

end C12.Matrix
