import LeafTesting.Construction.ColumnPool
import LeafTesting.Foundations.Growth
import LeafTesting.Foundations.Rounding
import LeafTesting.Foundations.TailRatio
import LeafTesting.LowerBound.Excess

namespace C12.Params
open Dim Indexed Empirical Protocol Columns

structure Ready (T k n : Nat) : Prop where
  large : 4^12 ≤ T
  hk : 0 < k
  lo : 4^(k-1) < T
  hi : T ≤ 4^k
  fl : 256*n^2 ≤ T*k
  fu : T*k < 256*(n+1)^2

theorem ready_exists (T : Nat) (ht : 4^12 ≤ T) : ∃ k n, Ready T k n := by
  obtain ⟨k,n,hk,l,u,f,g⟩ := round_exists T (by omega)
  exact ⟨k,n,ht,hk,l,u,f,g⟩

theorem Ready.size {T k n : Nat} (p : Ready T k n) : 4*k ≤ n :=
  eventual_growth T k n 4 p.large p.hk p.lo p.fu

theorem Ready.marks {T k n m : Nat} (p : Ready T k n) (marks : T*k ≤ 1024*m^2) :
    margin n ≤ min (2 * (m-(k-1))) (n-(k-1)) := by
  apply count_margin p.hk p.size
  have l := p.fl
  apply Nat.le_of_not_gt
  intro h
  have q := Nat.mul_self_lt_mul_self h
  have a := Nat.mul_lt_mul_of_pos_left q (by decide : 0 < 256)
  rw [show 256*(2*m*(2*m)) = 1024*m^2 by
    rw [Nat.pow_two, show 1024 = 256*2*2 from rfl]; ac_rfl] at a
  rw [Nat.pow_two] at l
  omega

theorem good_list {Coin : Type} {T k n : Nat} (p : Ready T k n)
    (t : Nat) (A : Table) (hb : t ≤ T)
    (is : List Nat) (w : Nat → Nat) (pos : 0 < weighted is w (fun _ ↦ 1))
    (validRows : ∀ i ∈ is, 1 ≤ i ∧ i ≤ T^5)
    (xs : List Nat) (len : xs.length = T) (nd : xs.Nodup) (x : Nat → Subtype (domain t))
    (same : ∀ j ∈ xs, (x j).val.1 = T)
    (inj : ∀ j ∈ xs, ∀ q ∈ xs, (x j).val.2 = (x q).val.2 → j = q)
    (coins : List Coin) (cw : Coin → Nat) (pol : Coin → Policy)
    (vp : 0 < weighted coins cw (fun _ ↦ 1))
    (marks : ∀ i ∈ is, T*k ≤ 1024*(hits (A T i) (xs.map (fun j ↦ (x j).val.2)))^2)
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → (∀ j ∈ s, 1 ≤ j ∧ j ≤ T^3) →
      4^(2*k)*rowTail is w (A T) k s ≤ weighted is w (fun _ ↦ 1)) :
    let V := weighted coins cw (fun _ ↦ 1)
    0 < V ∧ ∃ y : Nat → Bool, Excess 8192 T k V (Q (evaluate t A) x xs y * V)
      (weighted coins cw (fun c ↦ fixedLoss xs (pol c) y)) := by
  let W := weighted is w (fun _ ↦ 1)
  let V := weighted coins cw (fun _ ↦ 1)
  let R := 4^xs.length
  let cap := W / 4^(2*k)
  obtain ⟨y,b⟩ := block_fixed_Q t T A hb is w pos validRows xs nd x same inj coins cw pol
    n k (margin n) cap p.hk (fun i hi ↦ p.marks (marks i hi)) (by
      intro s hs ns valid
      apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
      rw [Nat.mul_comm]
      exact tail s hs ns valid)
  have ht := p.large
  have ratio := tail_ratio T k W cap R (by omega) p.hk p.hi (Nat.mul_div_le W _)
  have nz : 0 < W*R := Nat.mul_pos pos (Nat.pow_pos (by decide))
  refine ⟨vp,y,excess_of_gain (c := 1) (G := margin n * (R*W-4^(k-1)*(cap*R))*V)
    nz p.fu ?_ ?_⟩
  · have a := Nat.mul_le_mul_right (margin n*V) ratio
    simpa only [Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using a
  · rw [← Nat.mul_assoc 2]
    exact b

end C12.Params
