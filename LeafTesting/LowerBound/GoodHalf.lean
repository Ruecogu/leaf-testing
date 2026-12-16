import LeafTesting.Foundations.Decay
import LeafTesting.Foundations.Collision
import LeafTesting.Foundations.RowMoment
import LeafTesting.Foundations.RowUnion
namespace C12.Sampling
open Params

theorem row_quarter {T k n : Nat} (p : Ready T k n) (big : Huge T)
    (cols : List Nat) (hd : 0 < cols.length) (r : Nat → Bool)
    (density : 3*n*cols.length ≤ 4*T*hits r cols) :
    4*T^5*total (draws cols T) (fun xs ↦ if hits r xs ≤ n/2 then 1 else 0) ≤ cols.length^T := by
  have hr : hits r cols ≤ cols.length := List.length_filter_le _ _
  have q := decay p big hd hr density
  have a := Nat.le_trans (Nat.mul_le_mul_left _ (row_lower cols T r (n/2))) q
  have u := (sizes p big).2.2
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_pow,
    show groups n k + (T - n/2) = T+(10*k+2) by unfold groups; omega,
    Nat.pow_add, Nat.mul_assoc] at a
  have b := Nat.le_of_mul_le_mul_left a (Nat.pow_pos (by decide))
  have c : 4*T^5 ≤ 2^(10*k+2) := by
    rw [Nat.pow_add, Nat.mul_comm (2^(10*k))]
    apply Nat.mul_le_mul_left
    have z := Nat.pow_le_pow_left p.hi 5
    rw [show 4 = 2^2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul,
      show 2*(k*5) = 10*k by omega] at z
    exact z
  exact Nat.le_trans (Nat.mul_le_mul_right _ c) b

theorem good_half {T k n : Nat} (p : Ready T k n) (big : Huge T)
    (cols : List Nat) (nd : cols.Nodup) (len : cols.length = T^3)
    (is : List Nat) (num : is.length = T^5) (rows : Nat → Nat → Bool)
    (density : ∀ i ∈ is, 3*n*cols.length ≤ 4*T*hits (rows i) cols) :
    (draws cols T).length ≤ 2*total (draws cols T)
      (fun xs ↦ if okList is rows (n/2) xs then 1 else 0) := by
  have ht := p.large
  have tp : 0 < T := by omega
  have hd : 0 < cols.length := by rw [len]; exact Nat.pow_pos tp
  let B := cols.length^T / (4*T^5)
  have b := union_good (draws cols T) is rows (n/2) B (by
    intro i hi
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos tp))).mpr
    rw [Nat.mul_comm]
    exact row_quarter p big cols hd (rows i) (density i hi))
  have small : 4*(is.length*B) ≤ cols.length^T := by
    rw [num, ← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have c := collision cols T nd
  have le : 2*(T*(T-1)) ≤ cols.length := by
    rw [len, show T^3 = T*(T*T) by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm],
      Nat.mul_left_comm]
    exact Nat.mul_le_mul_left T (Nat.mul_le_mul (by omega) (by omega))
  have d := Nat.le_trans (Nat.mul_le_mul_left 2 c)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ le)
  rw [← Nat.mul_assoc, show 2*(2*cols.length) = cols.length*4 by omega, Nat.mul_assoc] at d
  have coll := Nat.le_of_mul_le_mul_left d hd
  rw [draws_length] at b ⊢
  omega

theorem ok_marks {T k n : Nat} (p : Ready T k n) (is : List Nat)
    (rows : Nat → Nat → Bool) (xs : List Nat) (ok : okList is rows (n/2) xs = true) :
    xs.Nodup ∧ ∀ i ∈ is, T*k ≤ 1024*(hits (rows i) xs)^2 := by
  simp [okList,List.all_eq_true] at ok
  refine ⟨ok.1,?_⟩
  intro i hi
  have h := ok.2 i hi
  have q := Nat.pow_le_pow_left (show n+1 ≤ 2*hits (rows i) xs by omega) 2
  rw [Nat.mul_pow] at q
  have a := p.fu
  omega

end C12.Sampling
