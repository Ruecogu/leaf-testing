import LeafTesting.Probing.Comparison

namespace C12.FiniteLower
/-- For each bad outcome pay its upper-bound allowance; on every good
    outcome the nonnegative cost is at least d. -/
theorem weighted_good_event {α : Type} (xs : List α) (weight cost : α → Nat)
    (bad : α → Bool) (d : Nat)
    (lower : ∀ x ∈ xs, bad x = false → d ≤ cost x) :
    d * weighted xs weight (fun _ ↦ 1) ≤ weighted xs weight cost +
      d * weighted xs weight (fun x ↦ if bad x then 1 else 0) := by
  have point : ∀ x ∈ xs, d ≤ cost x + d * (if bad x then 1 else 0) := by
    intro x hx
    cases hb : bad x with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
               exact lower x hx hb
    | true => simp only [↓reduceIte, Nat.mul_one]; omega
  have q := weighted_mono xs weight (fun _ ↦ d)
    (fun x ↦ cost x + d * (if bad x then 1 else 0)) point
  rw [weighted_const] at q
  rw [weighted_add] at q
  rw [weighted_scale] at q
  exact q
end C12.FiniteLower

namespace C12.FiniteLower
theorem weighted_good_event_budget {α : Type} (xs : List α) (weight cost : α → Nat)
    (bad : α → Bool) (d budget : Nat)
    (lower : ∀ x ∈ xs, bad x = false → d ≤ cost x)
    (budgetBound : weighted xs weight (fun x ↦ if bad x then 1 else 0) ≤ budget) :
    d * (weighted xs weight (fun _ ↦ 1) - budget) ≤ weighted xs weight cost := by
  have q := weighted_good_event xs weight cost bad d lower
  have r := Nat.mul_le_mul_left d budgetBound
  rw [Nat.mul_sub]
  omega
end C12.FiniteLower
