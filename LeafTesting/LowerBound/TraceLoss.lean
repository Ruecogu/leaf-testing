import LeafTesting.Protocol.VisiblePolicy
import LeafTesting.LowerBound.Loss

namespace C12.Trace
open Protocol

variable (row : Nat → Bool) (env : Nat → Fin 4)

/-- Loss is evaluated on the assigned labels, including those hidden by a skip. -/
def learner : List Observation → Nat
  | [] => 0
  | .skip p :: rest => (if Loss.label (row p) (env p) then 1 else 0) + learner rest
  | .probe p _ :: rest => (if Loss.label (row p) (env p) then 0 else 1) + learner rest

def comparator (coords : List Nat) : Nat :=
  (coords.map (fun p ↦ if row p == Loss.label (row p) (env p) then 0 else 1)).sum

def bCount : List Observation → Nat
  | [] => 0
  | .skip p :: rest => (if row p then 1 else 0) + bCount rest
  | .probe _ _ :: rest => bCount rest

def cCount (obs : List Observation) : Nat :=
  ((probePositions obs).map (fun p ↦ if row p then 0 else 1)).sum

def positive (obs : List Observation) : Nat :=
  ((probePositions obs).map (fun p ↦ if row p then 0 else if env p == 3 then 1 else 0)).sum

theorem comparator_perm {xs ys : List Nat} (h : xs.Perm ys) :
    comparator row env xs = comparator row env ys :=
  by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [comparator] at *; omega
    | swap => simp [comparator, Nat.add_left_comm]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem trace_loss (obs : List Observation) :
    2 * learner row env obs + 4 * positive row env obs =
    2 * comparator row env (processed obs) + 2 * bCount row obs + 2 * cCount row obs := by
  induction obs with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | skip p =>
      cases h : row p <;> by_cases e : env p = 3 <;>
        simp [learner, comparator, processed, bCount, cCount, positive, probePositions,
          Loss.label, h, e] at ih ⊢ <;> omega
    | probe p y =>
      cases h : row p <;> by_cases e : env p = 3 <;>
        simp [learner, comparator, processed, bCount, cCount, positive, probePositions,
          Loss.label, h, e] at ih ⊢ <;> omega

theorem execute_loss (π : Policy) (row : Nat → Bool) (env : Nat → Fin 4) (coords : List Nat) :
    let obs := execute π row env coords.length [] coords
    2 * learner row env obs + 4 * positive row env obs =
    2 * comparator row env coords + 2 * bCount row obs + 2 * cCount row obs :=
  (comparator_perm row env (execute_processes_all π row env coords.length [] coords
    (Nat.le_refl _))) ▸ trace_loss row env (execute π row env coords.length [] coords)

end C12.Trace
