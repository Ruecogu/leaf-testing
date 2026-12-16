import LeafTesting.Construction.MatrixModel
import LeafTesting.Construction.UpperMoment

namespace C12.Matrix
open Params Sampling

private def lift64 (b : Bool) : Nat := if b then 64 else 1

private theorem hit_prod (r : Row) (s : List Nat) :
    prod lift64 r s = 64^hits r s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases h : r i <;> simp [prod, ih, lift64, hits, h, Nat.pow_succ, Nat.mul_comm]

theorem small_row {T k n : Nat} (p : Ready T k n) (big : Huge T) (cs s : List Nat)
    (nd : cs.Nodup) (ns : s.Nodup) (sub : s ⊆ cs) (len : s.length ≤ n) :
    32^k * (rowLaw T n cs).E (fun r ↦ indicator r k s) ≤ (rowLaw T n cs).mass := by
  have pos : 0 < T := Nat.lt_of_lt_of_le (by decide : 0 < 4^12) p.large
  have step : (bit T (2*n)).E lift64 = T+126*n := by
    have h := (sizes p big).2.2
    simp [bit, lift64]
    omega
  have moment := product_law (bit T (2*n)) (fun _ ↦ false) lift64 cs s nd ns sub
  rw [bit_mass p big, step] at moment
  have markov : 64^k * (rowLaw T n cs).E (fun r ↦ indicator r k s) ≤
      (rowLaw T n cs).E (fun r ↦ prod lift64 r s) := by
    rw [← Law.mul]
    apply Law.mono
    intro r
    rw [hit_prod]
    unfold indicator
    split
    · rename_i hk
      rw [Nat.mul_one]
      exact Nat.pow_le_pow_right (by decide) hk
    · simp
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (n := k) (by decide : 0 < 2))
    (Nat.pow_pos (n := s.length) pos))
  calc
    _ = T^s.length * (64^k * (rowLaw T n cs).E (fun r ↦ indicator r k s)) := by
      rw [show 64 = 2*32 from rfl, Nat.mul_pow]
      ac_rfl
    _ ≤ T^s.length * (rowLaw T n cs).E (fun r ↦ prod lift64 r s) :=
      Nat.mul_le_mul_left _ markov
    _ = (T+126*n)^s.length * (rowLaw T n cs).mass := moment
    _ ≤ _ := Nat.mul_le_mul_right _ (small_moment p big _ len)

end C12.Matrix
