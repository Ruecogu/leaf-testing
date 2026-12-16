import LeafTesting.Construction.MatrixModel
import LeafTesting.Construction.DenseMoment
namespace C12.Matrix
open Params Sampling

private def factor (b : Bool) : Nat := if b then 1 else 2

private theorem factor_hits (r : Row) (cs : List Nat) :
    2^cs.length = 2^(hits r cs) * prod factor r cs := by
  induction cs with
  | nil => simp [prod,hits]
  | cons j cs ih =>
    rw [List.length_cons, Nat.pow_succ, ih, prod]
    cases e : r j <;> simp [hits, e, factor, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm]

private theorem row_dense_bound {T k n : Nat} (p : Ready T k n) (big : Huge T)
    (cs : List Nat) (nd : cs.Nodup) (len : cs.length = T^3) :
    4*T^5 * (rowLaw T n cs).E (fun r ↦ if hits r cs ≤ n*T^2 then 1 else 0) ≤
      (rowLaw T n cs).mass := by
  have nt := (sizes p big).2.2
  have ht : 0 < T := by have := p.large; omega
  have pos : 0 < (bit T (2*n)).mass := by rw [bit_mass p big]; exact ht
  have hf : (bit T (2*n)).E factor = 2*T-2*n := by simp [bit, factor]; omega
  let P := rowLaw T n cs
  let fail := fun r : Row ↦ if hits r cs ≤ n*T^2 then 1 else 0
  have moment : P.E (fun r ↦ prod factor r cs) = (2*T-2*n)^(T^3) := by
    unfold P rowLaw
    rw [full_prod _ pos _ factor cs nd, len, hf]
  have bound : 2^cs.length * P.E fail ≤ 2^(n*T^2) * P.E (fun r ↦ prod factor r cs) := by
    rw [← P.mul, ← P.mul]
    apply P.mono
    intro r
    unfold fail
    split
    · rename_i hr
      rw [Nat.mul_one, factor_hits r cs]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)
    · simp
  rw [moment, len] at bound
  have scale : 4*T^5 ≤ 2^(10*k+2) := by
    calc
      _ ≤ 4*(4^k)^5 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left p.hi 5)
      _ = 2^(10*k+2) := by
        rw [Nat.pow_add, Nat.mul_comm 4, show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_mul]
        congr 2
        omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide) : 0 < 2^(T^3))
  calc
    _ = 4*T^5 * (2^(T^3) * P.E fail) := by rw [Nat.mul_left_comm]
    _ ≤ 2^(10*k+2) * (2^(n*T^2) * (2*T-2*n)^(T^3)) := Nat.mul_le_mul scale bound
    _ = 2^(n*T^2+(10*k+2))*(2*T-2*n)^(T^3) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (10*k+2)]
    _ ≤ (2*T)^(T^3) := dense_moment p big
    _ = _ := by rw [Nat.mul_pow, row_mass p big, len]

theorem dense_row {T k n : Nat} (p : Ready T k n) (big : Huge T) (cs rs : List Nat)
    (nd : cs.Nodup) (nr : rs.Nodup) (len : cs.length = T^3) (i : Nat) (hi : i ∈ rs) :
    4*T^5 * (matLaw T n cs rs).E (fun A ↦ if hits (A i) cs ≤ n*T^2 then 1 else 0) ≤
      (matLaw T n cs rs).mass := by
  have pos : 0 < (rowLaw T n cs).mass := by
    rw [row_mass p big]
    exact Nat.pow_pos (by have := p.large; omega)
  have q := product_law (rowLaw T n cs) (fun _ _ ↦ false)
    (fun r ↦ if hits r cs ≤ n*T^2 then 1 else 0) rs [i] nr (by simp) (by simpa using hi)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one, prod, Nat.mul_one] at q
  apply Nat.le_of_mul_le_mul_left _ pos
  unfold matLaw
  rw [Nat.mul_left_comm, q, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (row_dense_bound p big cs nd len)

end C12.Matrix
