import LeafTesting.LowerBound.Loss
import LeafTesting.LowerBound.FiniteLower
namespace C12.FiniteLower
/-- Finite good-event lower bound applied to the two-hit-count alternatives. -/
theorem failed_hits_weighted {α : Type} (xs : List α) (weight : α → Nat)
    (marked hits skipped unmarked : α → Nat) (n k budget d : Nat)
    (bad : α → Bool) (positive : 0 < k)
    (good : ∀ x ∈ xs, bad x = false → hits x < k ∧
      (marked x ≤ skipped x + hits x ∨ n ≤ unmarked x + hits x))
    (uniform : ∀ x ∈ xs, d ≤ min (2 * (marked x - (k-1))) (n - (k-1)))
    (budgetBound : weighted xs weight (fun x ↦ if bad x then 1 else 0) ≤ budget) :
    d * (weighted xs weight (fun _ ↦ 1) - budget) ≤
      weighted xs weight (fun x ↦ 2 * skipped x + unmarked x) := by
  apply weighted_good_event_budget xs weight _ bad d budget _ budgetBound
  intro x hx hb
  obtain ⟨few, alt⟩ := good x hx hb
  exact Nat.le_trans (uniform x hx) (Loss.failed_hits_count (marked x) (hits x)
    (skipped x) (unmarked x) n k positive few alt)
end C12.FiniteLower
