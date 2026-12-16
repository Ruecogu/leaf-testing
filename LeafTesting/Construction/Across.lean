import LeafTesting.Construction.SmallRow
import LeafTesting.Construction.MatrixModel
import LeafTesting.Construction.UpperMoment
namespace C12.Matrix
open Params Sampling Indexed

theorem amplify {T k n a e : Nat} (p : Ready T k n) (hk : 64 ≤ k) (ha : 0 < a)
    (rare : 32^k*e ≤ a) :
    (a+(2^48-1)*e)^(T^5) ≤ 2^(T^3)*a^(T^5) := by
  have tp := p.large
  have q : T^3 ≤ T^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have s : 4*(2^48-1)*T^2 ≤ 32^k := by
    have c := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      (Nat.pow_le_pow_left p.hi 2)
    rw [show 4 = 2^2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add,
      show k + 2*(k*2) = 5*k by omega, Nat.pow_mul] at c
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 4*(2^48-1) ≤ 2^64)) c
  apply power_cap ha (by exact Nat.pow_pos (by omega))
  calc
    _ ≤ 2*((2^48-1)*e)*(2*T^5) := Nat.mul_le_mul_left _ (by omega)
    _ = 4*(2^48-1)*T^2*e*T^3 := by
      rw [show T^5 = T^2*T^3 from Nat.pow_add T 2 3, show 4 = 2*2 from rfl]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ s) rare)

theorem many {T k n h : Nat} (p : Ready T k n) (bad : T^5 < 4^(2*k)*h) :
    T^3+2+T^3 ≤ 48*h := by
  have tp := p.large
  have u := Nat.pow_le_pow_left (Nat.le_of_lt (ceil_strict T k p.hk p.lo)) 2
  rw [← Nat.pow_mul,Nat.mul_comm k 2,Nat.mul_pow] at u
  have q := Nat.lt_of_lt_of_le bad (Nat.mul_le_mul_right h u)
  rw [show T^5 = T^2*T^3 from Nat.pow_add T 2 3, Nat.mul_comm (4^2), Nat.mul_assoc] at q
  have d := Nat.lt_of_mul_lt_mul_left q
  have l : 2 ≤ T^3 := Nat.le_trans (by omega : 2 ≤ T) (Nat.le_self_pow (by decide) _)
  omega

def weight (s : List Nat) (k : Nat) (r : Row) :=
  1+(2^48-1)*indicator r k s

theorem prod_weight (s rs : List Nat) (k : Nat) (A : Mat) :
    prod (weight s k) A rs = 2^(48*rowTail rs (fun _ ↦ 1) A k s) := by
  induction rs with
  | nil => simp [prod,rowTail,weighted]
  | cons i rs ih =>
    rw [prod,ih]
    simp only [rowTail,weighted,List.map_cons,List.sum_cons,Nat.one_mul,Nat.mul_add,
      Nat.pow_add,weight]
    congr 1
    unfold indicator
    split <;> decide




def over (T k : Nat) (rs s : List Nat) (A : Mat) :=
  if T^5 < 4^(2*k)*rowTail rs (fun _ ↦ 1) A k s then 1 else 0

theorem across {T k n : Nat} (p : Ready T k n) (big : Huge T) (hk : 64 ≤ k)
    (cs rs s : List Nat) (nd : cs.Nodup) (nr : rs.Nodup) (lr : rs.length = T^5)
    (ns : s.Nodup) (sub : s ⊆ cs) (len : s.length ≤ n) :
    4*2^(T^3)*(matLaw T n cs rs).E (over T k rs s) ≤ (matLaw T n cs rs).mass := by
  let P := rowLaw T n cs
  let Q := matLaw T n cs rs
  have tp := p.large
  have hp : 0 < P.mass := by unfold P; rw [row_mass p big]; exact Nat.pow_pos (by omega)
  have h := Q.mono (fun A ↦ 2^(T^3+2+T^3)*over T k rs s A)
    (fun A ↦ prod (weight s k) A rs) (by
      intro A
      rw [prod_weight]
      unfold over
      split
      next bad => rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by decide) (many p bad)
      next => simp)
  rw [Q.mul] at h
  have ev : P.E (weight s k) = P.mass+(2^48-1)*P.E (fun r ↦ indicator r k s) := by
    unfold weight
    rw [P.add,P.mul]
    rfl
  have q := amplify p hk hp (small_row p big cs s nd ns sub len)
  unfold Q at h
  unfold matLaw at h ⊢
  rw [full_prod P hp _ _ rs nr,lr,ev] at h
  rw [mass_iid,lr]
  have b := Nat.le_trans h q
  rw [Nat.pow_add,Nat.pow_add, Nat.mul_comm (2^(T^3)*2^2),Nat.mul_assoc] at b
  rw [Nat.mul_comm (2^(T^3)) (2^2)] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide : 0 < 2))

end C12.Matrix
