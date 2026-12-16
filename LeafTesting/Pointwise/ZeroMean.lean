import LeafTesting.Pointwise.Elim

namespace C12.Elim
open Protocol Adaptive

theorem zero_partition (π : Policy) (r : Rule) (e : Env) (fuel : Nat)
    (hist : History) (xs : List Nat) :
    let obs := execute π r e fuel hist xs
    zeros obs + Trace.positive r e obs = Trace.cCount r obs := by
  induction fuel generalizing hist xs with
  | zero => rfl
  | succ fuel ih =>
    simp only [execute]
    split
    · rfl
    next he =>
      split
      · let p := (π hist xs he).1.val
        have h := ih (.probe p (r p || e p == 3) :: hist) (xs.erase p)
        unfold p at h
        cases hr : r (π hist xs he).1.val <;>
          cases hn : (e (π hist xs he).1.val == 3) <;>
          simp only [hr, hn, zeros, Trace.positive, Trace.cCount, probePositions, Bool.or_false, Bool.false_or, Bool.true_or, List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
      · exact ih _ _

theorem zero_mean (xs : List Nat) (a : Env) (π : Policy) (r : Rule) (nd : xs.Nodup) :
    3 * productSum xs a (fun e ↦ Trace.learner r e (play xs π r e)) =
    3 * productSum xs a (fun e ↦ Trace.comparator r e xs) +
    3 * productSum xs a (fun e ↦ Counts.bCount r (play xs π r e)) +
    2 * productSum xs a (fun e ↦ zeros (play xs π r e)) := by
  have z (e : Env) : zeros (play xs π r e) + Trace.positive r e (play xs π r e) =
      Trace.cCount r (play xs π r e) := zero_partition π r e xs.length [] xs
  have h := congrArg (productSum xs a) (funext z)
  rw [Adaptive.add] at h
  have b := adaptive_loss xs a π r nd
  have c (e : Env) := (cost_agree r (play xs π r e)).2
  simp only [cost, Adaptive.add, scale, ← c] at b
  have p := pos_mean xs a π r nd
  omega

end C12.Elim
