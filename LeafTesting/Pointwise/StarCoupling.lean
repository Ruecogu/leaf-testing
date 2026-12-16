import LeafTesting.LowerBound.AdaptiveLoss
namespace C12.Star
open Protocol Adaptive

theorem agree (π : Policy) (m r s : Nat → Bool) (e f : Env)
    (same : ∀ j, m j = false → Loss.label (r j) (e j) = Loss.label (s j) (f j))
    (fuel : Nat) (hist : History) (xs : List Nat)
    (miss : hits m (probePositions (execute π r e fuel hist xs)) = 0) :
    execute π r e fuel hist xs = execute π s f fuel hist xs := by
  induction fuel generalizing hist xs with
  | zero => rfl
  | succ fuel ih =>
    simp only [execute] at miss ⊢
    split at miss
    next he => simp [he]
    next he =>
      simp only [he, ↓reduceDIte]
      split at miss
      next act =>
        let p := (π hist xs he).1.val
        have off : m p = false := by
          cases h : m p with
          | false => rfl
          | true =>
            unfold p at h
            simp [probePositions,hits,h] at miss
        have eq := same p off
        unfold Loss.label p at eq
        simp only [act, ↓reduceIte, ← eq]
        unfold p at off
        simp only [probePositions,hits,List.filter_cons,off,Bool.false_eq_true,↓reduceIte] at miss
        exact congrArg (List.cons _) (ih _ _ miss)
      next act =>
        simp only [act]
        exact congrArg (List.cons _) (ih _ _ miss)

theorem no_probe_iff (xs : List Nat) (π : Policy) (m r s : Nat → Bool) (e f : Env)
    (same : ∀ j, m j = false → Loss.label (r j) (e j) = Loss.label (s j) (f j)) :
    hits m (probes xs π r e) = 0 ↔ hits m (probes xs π s f) = 0 := by
  unfold probes play
  constructor
  · intro h
    rwa [← agree π m r s e f same xs.length [] xs h]
  · intro h
    rwa [← agree π m s r f e (fun j hj ↦ (same j hj).symm) xs.length [] xs h]

theorem star_missed (xs : List Nat) (π : Policy) (m : Nat → Bool) (e : Env)
    (miss : hits m (probes xs π (fun _ ↦ false) e) = 0) :
    Counts.bCount m (play xs π m e) = hits m xs := by
  have z := (no_probe_iff xs π m (fun _ ↦ false) m e e (by
    intro j hj
    rw [hj])).mp miss
  have perm := execute_processes_all π m e xs.length [] xs (Nat.le_refl _)
  have eq : hits m xs = hits m (processed (play xs π m e)) := (perm.filter m).length_eq.symm
  unfold probes at z
  rw [eq, Counts.marked_partition, z, Nat.add_zero]

theorem star_cost (xs : List Nat) (π : Policy) (m : Nat → Bool) (e : Env)
    (miss : hits m (probes xs π (fun _ ↦ false) e) = 0) :
    2 * hits m xs ≤ Adaptive.cost m (play xs π m e) := by
  rw [Adaptive.cost, star_missed xs π m e miss]
  exact Nat.le_add_right _ _

theorem star_loss (xs : List Nat) (π : Policy) (m : Nat → Bool) (e : Env)
    (miss : hits m (probes xs π (fun _ ↦ false) e) = 0) :
    hits m xs ≤ Trace.learner m e (play xs π m e) := by
  rw [← star_missed xs π m e miss]
  suffices ∀ obs, Counts.bCount m obs ≤ Trace.learner m e obs from this _
  intro obs
  induction obs with
  | nil => exact Nat.le_refl 0
  | cons a obs ih =>
    cases a with
    | skip j =>
      simp only [Counts.bCount, Trace.learner]
      apply Nat.add_le_add _ ih
      cases h : m j <;> simp [Loss.label]
    | probe j y =>
      exact Nat.le_trans ih (Nat.le_add_left _ _)

end C12.Star
