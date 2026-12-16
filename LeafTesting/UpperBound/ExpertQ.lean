import LeafTesting.UpperBound.FlipExpert
import LeafTesting.UpperBound.FlipCount
import LeafTesting.Protocol.Empirical

namespace C12.Dim
open Empirical

def mismatch (ps ys : List Bool) :=
  ((ps.zip ys).map (fun z ↦ if z.1 == z.2 then 0 else 1)).sum

theorem mismatch_map (xs : List Nat) (p y : Nat → Bool) :
    mismatch (xs.map p) (xs.map y) = errors xs p y := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mismatch,errors] at ih ⊢; exact ih

theorem expert_Q {X I : Type} [Nonempty I] (h : I → X → Bool)
    (x : Nat → X) (xs : List Nat) (y : Nat → Bool) {d : Nat}
    (bound : ¬ Shat h (d+1) (fun _ ↦ True)) :
    ∃ m ∈ masks xs.length d,
      mismatch (expert h (fun _ ↦ True) m (xs.map x)) (xs.map y) = Q h x xs y := by
  obtain ⟨m,l,c,e⟩ := expert_cover h (best h x xs y) (xs.map x) bound True.intro
  refine ⟨m,(mem_masks m _ _).mpr ⟨l.trans (List.length_map x),c⟩,?_⟩
  rw [e, List.map_map, mismatch_map]
  rfl

theorem masks_pos (T d : Nat) : 0 < (masks T d).length := by
  induction T generalizing d with
  | zero => simp [masks]
  | succ T ih => cases d with
    | zero => simpa [masks] using ih 0
    | succ d => simp only [masks, List.length_append, List.length_map]; have := ih d; omega

theorem masks_two (T d : Nat) : 2 ≤ (masks (T+1) (d+1)).length := by
  simp only [masks, List.length_append, List.length_map]
  exact Nat.add_le_add (masks_pos T _) (masks_pos T _)


/-- Cleared denominators for z^d N ≤ (1+z)^T, z = a/b when b > 0. -/
theorem masks_scaled (a b : Nat) (ab : a ≤ b) (T d : Nat) :
    b^T * a^d * (masks T d).length ≤ (a+b)^T * b^d := by
  induction T generalizing d with
  | zero => simpa [masks] using Nat.pow_le_pow_left ab d
  | succ T ih =>
    cases d with
    | zero =>
      simp only [masks, List.length_map, Nat.pow_succ]
      have q := Nat.mul_le_mul (ih 0) (Nat.le_add_left b a)
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using q
    | succ d =>
      simp only [masks, List.length_append, List.length_map, Nat.mul_add]
      rw [Nat.pow_succ b T, Nat.pow_succ (a+b) T, Nat.pow_succ b d]
      have q := Nat.mul_le_mul_right b (ih (d+1))
      have r := Nat.mul_le_mul_right (a*b) (ih d)
      rw [Nat.pow_succ b d] at q
      rw [Nat.pow_succ a d] at q ⊢
      rw [Nat.mul_add ((a+b)^T), Nat.add_mul, Nat.add_comm (_ * a * _)]
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.add_le_add q r

end C12.Dim
