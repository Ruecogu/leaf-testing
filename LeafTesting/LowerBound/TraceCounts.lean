import LeafTesting.Protocol.VisiblePolicy
import LeafTesting.LowerBound.Loss

namespace C12.Counts
open Protocol

def bCount (row : Nat → Bool) : List Observation → Nat
  | [] => 0
  | .skip p :: rest => (if row p then 1 else 0) + bCount row rest
  | .probe _ _ :: rest => bCount row rest

def cCount (row : Nat → Bool) : List Observation → Nat
  | [] => 0
  | .skip _ :: rest => cCount row rest
  | .probe p _ :: rest => (if row p then 0 else 1) + cCount row rest

theorem marked_partition (row : Nat → Bool) (xs : List Observation) :
    hits row (processed xs) = bCount row xs + hits row (probePositions xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | skip p | probe p _ =>
      cases e : row p <;> simp [processed, probePositions, bCount, hits, e] at * <;> omega

theorem prefix_partition (row : Nat → Bool) (xs : List Observation) (n : Nat) :
    min n (probePositions xs).length ≤ cCount row xs + hits row ((probePositions xs).take n) := by
  induction xs generalizing n with
  | nil => simp [probePositions]
  | cons x xs ih =>
    cases x with
    | skip p => exact ih n
    | probe p y =>
      cases n with
      | zero => simp
      | succ n =>
        have h := ih n
        cases e : row p <;> simp [probePositions, cCount, hits, e] at * <;> omega

theorem execute_alternative (policy : Policy) (row : Nat → Bool) (noise : Nat → Fin 4)
    (coords : List Nat) (n : Nat) :
    let xs := execute policy row noise coords.length [] coords
    let h := hits row ((probePositions xs).take n)
    hits row coords ≤ bCount row xs + h ∨ n ≤ cCount row xs + h := by
  let xs := execute policy row noise coords.length [] coords
  have perm : (processed xs).Perm coords :=
    execute_processes_all policy row noise coords.length [] coords (Nat.le_refl _)
  have eq : hits row coords = hits row (processed xs) := (perm.filter row).length_eq.symm
  change hits row coords ≤ bCount row xs + hits row ((probePositions xs).take n) ∨
    n ≤ cCount row xs + hits row ((probePositions xs).take n)
  by_cases enough : n ≤ (probePositions xs).length
  · exact Or.inr (by simpa only [Nat.min_eq_left enough] using prefix_partition row xs n)
  · left
    rw [List.take_of_length_le (Nat.le_of_not_ge enough), eq, marked_partition]
    exact Nat.le_refl _

theorem execute_failure_bound (policy : Policy) (row : Nat → Bool) (noise : Nat → Fin 4)
    (coords : List Nat) (n k : Nat) (hk : 0 < k)
    (few : hits row ((probePositions (execute policy row noise coords.length [] coords)).take n) < k) :
    let xs := execute policy row noise coords.length [] coords
    min (2 * (hits row coords - (k-1))) (n - (k-1)) ≤ 2 * bCount row xs + cCount row xs :=
  Loss.failed_hits_count _ _ _ _ _ _ hk few (execute_alternative policy row noise coords n)

end C12.Counts
