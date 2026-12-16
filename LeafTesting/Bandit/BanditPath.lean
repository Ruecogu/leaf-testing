import LeafTesting.Protocol.Regret
import LeafTesting.Bandit.Bandit

namespace C12.Matrix
open Protocol Adaptive Empirical
noncomputable section

def chosenCost (action y : Bool) : ℝ := (Bandit.twiceCost action y : ℝ) / 2

def feedback (action y : Bool) : Option Bool := if action then some y else none

def readCost (action : Bool) (c : ℝ) : Option Bool :=
  if action then some (decide (c = 0)) else none

def sendCost (action : Bool) (o : Option Bool) : ℝ := chosenCost action (o.getD false)

theorem cost_to_feedback (action y : Bool) :
    readCost action (chosenCost action y) = feedback action y := by
  cases action <;> cases y <;> norm_num [readCost, chosenCost, Bandit.twiceCost, feedback]

theorem feedback_to_cost (action y : Bool) :
    sendCost action (feedback action y) = chosenCost action y := by
  cases action <;> cases y <;> rfl

def trajectoryDiff (p y : Nat → Bool) : History → ℝ
  | [] => 0
  | .skip j :: rest =>
    chosenCost false (y j) - chosenCost (p j) (y j) + trajectoryDiff p y rest
  | .probe j _ :: rest =>
    chosenCost true (y j) - chosenCost (p j) (y j) + trajectoryDiff p y rest

def banditDiff (T : Nat) {Ω : Type} (rule : Learner Ω) (h : H) (ω : Ω)
    (xy : Nat → X × Bool) : ℝ :=
  let xs := List.range T
  let x := fun j ↦ (xy j).1
  let y := fun j ↦ (xy j).2
  trajectoryDiff (predict h ∘ x) y (play xs (rule ω (xs.map x)) y (fun _ ↦ 0))

theorem trajectory_eq (p y : Nat → Bool) (obs : History) :
    trajectoryDiff p y obs = ((score y obs : ℝ) - errors (processed obs) p y) / 2 := by
  induction obs with
  | nil => simp [trajectoryDiff,score,processed,errors]
  | cons o obs ih =>
    cases o with
    | skip j | probe j _ =>
      rw [trajectoryDiff,ih,score,processed]
      cases hy : y j <;> cases hp : p j <;>
        norm_num [errors, chosenCost, Bandit.twiceCost,hy,hp] <;> ring

theorem bandit_path (T : Nat) {Ω : Type} (rule : Learner Ω) (h : H) (ω : Ω)
    (xy : Nat → X × Bool) :
    banditDiff T rule h ω xy = lossDiff T rule h ω xy / 2 := by
  let xs := List.range T
  let x := fun j ↦ (xy j).1
  let y := fun j ↦ (xy j).2
  let π := rule ω (xs.map x)
  let obs := play xs π y (fun _ ↦ 0)
  have perm : (processed obs).Perm xs :=
    execute_processes_all π y (fun _ ↦ 0) xs.length [] xs (Nat.le_refl _)
  have eq : errors (processed obs) (predict h ∘ x) y = errors xs (predict h ∘ x) y :=
    (perm.map (fun j ↦ if (predict h ∘ x) j == y j then 0 else 1)).sum_eq
  change trajectoryDiff (predict h ∘ x) y obs =
    ((score y obs : ℝ) - errors xs (predict h ∘ x) y) / 2
  rw [trajectory_eq, eq]

end
end C12.Matrix
