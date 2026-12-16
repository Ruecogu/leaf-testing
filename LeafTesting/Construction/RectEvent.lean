import LeafTesting.Construction.MatrixModel
import LeafTesting.Construction.RectPower

namespace C12.Matrix
open Params Sampling

def rect (u v : List Nat) (A : Mat) : Bool := u.all (fun i ↦ v.all (A i))

private theorem all_eq_prod {α : Type} (f : α → Bool) (x : Nat → α) (s : List Nat) :
    (if s.all (fun i ↦ f (x i)) then 1 else 0) =
    prod (fun a ↦ if f a then 1 else 0) x s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [prod, ← ih, List.all_cons]
    cases f (x i) <;> simp

private theorem combine_rect {s t a b c d m M : Nat}
    (pos : 0 < m) (hr : t^s * a = b^s * m) (hc : m^d * c = a^d * M) :
    t^(s*d)*c = b^(s*d)*M := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := d) pos)
  rw [Nat.mul_left_comm, hc, Nat.pow_mul, ← Nat.mul_assoc, ← Nat.mul_pow, hr,
    Nat.mul_pow, Nat.pow_mul, Nat.mul_left_comm, Nat.mul_assoc]

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
theorem rect_bound {T k n : Nat} (p : Ready T k n) (big : Huge T) (hk : 64 ≤ k)
    (cs rs u v : List Nat) (nd : cs.Nodup) (nr : rs.Nodup) (nu : u.Nodup) (nv : v.Nodup)
    (su : u ⊆ rs) (sv : v ⊆ cs) (lu : u.length = 32) (lv : v.length = 16) :
    4*((T^3)^16*(T^5)^32) * (matLaw T n cs rs).E (fun A ↦ if rect u v A then 1 else 0) ≤
      (matLaw T n cs rs).mass := by
  have hr := product_law (bit T (2*n)) (fun _ ↦ false) (fun b ↦ if b then 1 else 0)
    cs v nd nv sv
  have hc := product_law (rowLaw T n cs) (fun _ _ ↦ false)
    (fun r ↦ if v.all r then 1 else 0) rs u nr nu su
  have bitone : (bit T (2*n)).E (fun b ↦ if b then 1 else 0) = 2*n := by simp [bit]
  rw [bit_mass p big, bitone, lv] at hr
  rw [lu] at hc
  have roweq : (fun r : Row ↦ if v.all r then 1 else 0) =
      (fun r ↦ prod (fun b : Bool ↦ if b then 1 else 0) r v) :=
    funext (fun r ↦ all_eq_prod id r v)
  rw [roweq] at hc
  have tp : 0 < T := by have := p.large; omega
  have pos : 0 < (rowLaw T n cs).mass := by rw [row_mass p big]; exact Nat.pow_pos tp
  have full := combine_rect pos hr hc
  have recteq : (fun A : Mat ↦ if rect u v A then 1 else 0) =
      (fun A ↦ prod (fun r : Row ↦ if v.all r then 1 else 0) A u) :=
    funext (fun A ↦ all_eq_prod (fun r : Row ↦ v.all r) A u)
  rw [recteq, roweq, matLaw]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 16*32) tp)
  rw [Nat.mul_left_comm, full, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (rect_power p hk)

end C12.Matrix
