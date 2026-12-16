import LeafTesting.Pointwise.StarCoupling
import LeafTesting.Pointwise.ElimBound
namespace C12.Star
open Adaptive Elim Protocol

noncomputable def paid (T : Nat) (π : Policy) (r : Rule) (e : Env) : ℝ :=
  if hits r (probes (List.range T) π (fun _ => false) e) = 0 then 0 else 1

private theorem disjoint_hits (J : Nat) (r : Nat → Rule)
    (dis : ∀ p i j, r i p = true → r j p = true → i = j) (xs : List Nat) :
    ∑ i ∈ Finset.range J, (hits (r i) xs : ℝ) ≤ xs.length := by
  induction xs with
  | nil => simp [hits]
  | cons p xs ih =>
    have step (i : Nat) : (hits (r i) (p::xs) : ℝ) =
        hits (r i) xs + (if r i p then (1:ℝ) else 0) := by
      cases h : r i p <;> simp [hits,h]
    have one : ∑ i ∈ Finset.range J, (if r i p then (1:ℝ) else 0) ≤ 1 := by
      by_cases h : ∃ i ∈ Finset.range J, r i p = true
      · obtain ⟨i,hi,hp⟩ := h
        rw [Finset.sum_eq_single_of_mem i hi]
        · simp [hp]
        intro j _ ne
        exact ite_eq_right (fun hj ↦ ne (dis p j i hj hp))
      · push Not at h
        rw [Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (h i hi))]
        exact zero_le_one
    simp only [step,Finset.sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact add_le_add ih one

private theorem zero_cost (h : History) :
    Adaptive.cost (fun _ ↦ false) h = (probePositions h).length := by
  unfold Adaptive.cost
  induction h with
  | nil => rfl
  | cons a h ih =>
    cases a <;> simp [Counts.bCount,Counts.cCount,probePositions] at * <;> omega

theorem paid_sum (T J : Nat) (π : Policy) (r : Nat → Rule) (e : Env)
    (dis : ∀ p i j, r i p = true → r j p = true → i = j) :
    ∑ i ∈ Finset.range J, paid T π (r i) e ≤
      (Adaptive.cost (fun _ ↦ false) (play (List.range T) π (fun _ ↦ false) e) : ℝ) := by
  rw [zero_cost]
  apply le_trans _ (disjoint_hits J r dis (probes (List.range T) π (fun _ ↦ false) e))
  apply Finset.sum_le_sum
  intro i _
  unfold paid
  split
  · exact Nat.cast_nonneg _
  next h => exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem paid_bound (T : Nat) (π : Policy) (r : Rule) (e : Env) (a : ℝ) (ha : 0 < a) :
    let N := (hits r (List.range T) : ℝ)
    N ≤ (Adaptive.cost r (play (List.range T) π r e) : ℝ)/2 + a * paid T π r e + N^2/a := by
  intro N
  unfold paid
  split
  next miss =>
    have b := (Nat.cast_le (α := ℝ)).mpr (star_cost _ _ _ _ miss)
    push_cast at b
    have c : 0 ≤ N^2/a := by positivity
    change 2*N ≤ _ at b
    linarith only [b,c]
  next =>
    have h : N - a ≤ N^2/a := by
      apply (le_div_iff₀ ha).mpr
      nlinarith [sq_nonneg (N-a),sq_nonneg a,sq_nonneg N]
    have c := Nat.cast_nonneg (α := ℝ) (Adaptive.cost r (play (List.range T) π r e))
    linarith only [h,c]

end C12.Star
