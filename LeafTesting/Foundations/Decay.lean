import LeafTesting.LowerBound.GoodList
namespace C12.Sampling
open Params

theorem bern (a r b : Nat) : (a+b*r)*a^b ≤ a*(a+r)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc a ((a+r)^b)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (a+r) ih)
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_add, Nat.add_mul]
    omega

theorem eighth (a r b : Nat) (ha : 0 < a) (enough : 23*a ≤ 250*(b*r)) :
    2*(a^b)^8 ≤ ((a+r)^b)^8 := by
  have q : 273*a^b ≤ 250*(a+r)^b := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = (273*a)*a^b := by ac_rfl
      _ ≤ (250*(a+b*r))*a^b := Nat.mul_le_mul_right _ (by omega)
      _ = 250*((a+b*r)*a^b) := by ac_rfl
      _ ≤ 250*(a*(a+r)^b) := Nat.mul_le_mul_left _ (bern a r b)
      _ = _ := by ac_rfl
  have z := Nat.pow_le_pow_left q 8
  rw [Nat.mul_pow, Nat.mul_pow] at z
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 250^8)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 250^8*2 ≤ 273^8)) z

def groups (n k : Nat) := n/2 + (10*k+2)
def Huge (T : Nat) := (256*(4096*4096))^2 ≤ T

theorem sizes {T k n : Nat} (p : Ready T k n) (big : Huge T) :
    0 < n ∧ 100*(8*groups n k) ≤ 403*n ∧ 1024*n ≤ T := by
  have h := eventual_growth T k n 4096 big p.hk p.lo p.fu
  have hk := p.hk
  have fl := p.fl
  rw [Nat.pow_two, ← Nat.mul_assoc] at fl
  have h' := Nat.mul_le_mul_left T (by omega : 4*k ≤ n)
  rw [Nat.mul_left_comm T 4 k] at h'
  have q : 1024*n*n ≤ T*n := by
    rw [show 1024*n*n = 4*(256*n*n) by rw [show 1024 = 4*256 from rfl]; ac_rfl]
    omega
  unfold groups
  exact ⟨by omega, by omega,Nat.le_of_mul_le_mul_right q (by omega)⟩



theorem block_size {T n s D r : Nat} (t : 0 < T) (hs : 0 < s)
    (sn : 100*s ≤ 403*n) (nt : 1024*n ≤ T) (density : 3*n*D ≤ 4*T*r) :
    23*(2*D-r) ≤ 250*(T/s*r) := by
  let b := T/s
  have frac : 99*T ≤ 100*(b*s) := by
    have rem := Nat.mod_add_div T s
    have sm := Nat.mod_lt T hs
    unfold b
    rw [Nat.mul_comm (T/s)]
    omega
  have u := Nat.mul_le_mul_right D (Nat.mul_le_mul_right T sn)
  have v := Nat.mul_le_mul_right (b*s) density
  have z := Nat.mul_le_mul_right (n*D) frac
  have x : 184*(s*T*D) ≤ 1000*(T*r*(b*s)) := by
    rw [Nat.mul_assoc 100 s T, Nat.mul_assoc 403 n T,
      Nat.mul_assoc 100, Nat.mul_assoc 403] at u
    rw [Nat.mul_comm n T] at u
    rw [Nat.mul_assoc 3, Nat.mul_assoc 4, Nat.mul_assoc 3, Nat.mul_assoc 4,
        Nat.mul_comm (n*D)] at v
    rw [Nat.mul_assoc 99, Nat.mul_assoc 100, ← Nat.mul_assoc T n D] at z
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) (Nat.mul_pos hs t))
  calc
    _ ≤ 4*(s*T)*(23*(2*D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    _ = 184*(s*T*D) := by rw [show 184 = 4*23*2 from rfl]; ac_rfl
    _ ≤ _ := x
    _ = _ := by unfold b; rw [show 1000 = 4*250 from rfl]; ac_rfl

theorem decay {T k n D r : Nat} (p : Ready T k n) (big : Huge T)
    (hd : 0 < D) (hr : r ≤ D) (density : 3*n*D ≤ 4*T*r) :
    2^(groups n k)*(2*D-r)^T ≤ (2*D)^T := by
  obtain ⟨hn,sn,nt⟩ := sizes p big
  let g := groups n k
  let s := 8*g
  let b := T/s
  let a := 2*D-r
  have hs : 0 < s := by unfold s g groups; omega
  have h := eighth a r b (by unfold a; omega) (block_size (by omega) hs sn nt density)
  rw [show a+r = 2*D by unfold a; omega] at h
  have q := Nat.pow_le_pow_left h g
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at q
  have le : b*s ≤ T := Nat.div_mul_le_self T s
  have y := Nat.mul_le_mul q (Nat.pow_le_pow_left (Nat.sub_le (2*D) r) (T-b*s))
  change 2^g*a^(b*s)*a^(T-b*s) ≤ (2*D)^(b*s)*(2*D)^(T-b*s) at y
  rwa [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le le] at y

end C12.Sampling
