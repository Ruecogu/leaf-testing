import LeafTesting.LowerBound.AdaptiveSum
import LeafTesting.Probing.ProbeStable
import LeafTesting.LowerBound.TraceLoss
import LeafTesting.LowerBound.TraceCounts

namespace C12.Adaptive
open Protocol
variable (xs : List Nat) (a : Env) (π : Policy) (r : Nat → Bool)

abbrev play (e : Env) := execute π r e xs.length [] xs
abbrev probes (e : Env) := probePositions (play xs π r e)

theorem pos_mean (nd : xs.Nodup) :
    4 * productSum xs a (fun e ↦ Trace.positive r e (play xs π r e)) =
      productSum xs a (fun e ↦ Trace.cCount r (play xs π r e)) := by
  have ex (e : Env) (f : Nat → Nat) := expand xs (probes xs π r e) f
    (Stable.probes_nodup π r e [] xs nd) nd
    (fun _ hp ↦ (execute_exact_once π r e [] xs nd).2 _ |>.mp
      ((Stable.probes_sublist _).subset hp))
  unfold Trace.positive Trace.cCount
  simp only [probes] at ex
  simp only [ex]
  apply linear
  intro p hp
  let g := fun e : Env ↦ if p ∈ probes xs π r e then (if r p then 0 else 1) else 0
  have inv : ∀ e v, g (setNoise e p v) = g e := by
    intro e v
    simp only [g, probes, play, Stable.probe_stable]
  have eq (e : Env) :
      (if p ∈ probes xs π r e then (if r p then 0 else if e p == 3 then 1 else 0) else 0) =
      (if e p == 3 then g e else 0) := by
    unfold g
    split <;> split <;> simp_all
  exact (congrArg (fun f ↦ 4 * productSum xs a f) (funext eq)).trans (quarter xs a nd p hp g inv)

theorem cost_agree (obs : History) :
    Trace.bCount r obs = Counts.bCount r obs ∧ Trace.cCount r obs = Counts.cCount r obs := by
  induction obs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x obs ih =>
    cases x <;> simp_all [Trace.bCount, Counts.bCount, Trace.cCount, Counts.cCount, probePositions]

def cost (obs : History) := 2 * Counts.bCount r obs + Counts.cCount r obs

theorem adaptive_loss (nd : xs.Nodup) :
    2 * productSum xs a (fun e ↦ Trace.learner r e (play xs π r e)) =
    2 * productSum xs a (fun e ↦ Trace.comparator r e xs) +
      productSum xs a (fun e ↦ cost r (play xs π r e)) := by
  have eq (e : Env) :
      2 * Trace.learner r e (play xs π r e) + 4 * Trace.positive r e (play xs π r e) =
      2 * Trace.comparator r e xs + cost r (play xs π r e) + Trace.cCount r (play xs π r e) := by
    have h := Trace.execute_loss π r e xs
    have b := cost_agree r (play xs π r e)
    unfold cost
    unfold play at *
    omega
  have h := congrArg (productSum xs a) (funext eq)
  simp only [add, scale, pos_mean xs a π r nd] at h
  exact Nat.add_right_cancel h
end C12.Adaptive
