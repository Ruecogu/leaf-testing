import Init

namespace C12.Loss
/-- Prediction and comparator loss on one binary label. -/
def mistake (prediction label : Bool) : Int := if prediction == label then 0 else 1

def excess (action marked label : Bool) : Int := mistake action label - mistake marked label

/-- Four equiprobable independent noise values, with marked positions forced to one. -/
def label (marked : Bool) (noise : Fin 4) : Bool := marked || noise == 3

def fourExcess (action marked : Bool) : Int :=
  excess action marked (label marked 0) + excess action marked (label marked 1) +
  excess action marked (label marked 2) + excess action marked (label marked 3)

def skippedMarked (action marked : Bool) : Int := if marked && !action then 1 else 0

def probedUnmarked (action marked : Bool) : Int := if !marked && action then 1 else 0

/-- The integer identity is the one-step, unconditional noise average;
    it does not assert conditional independence after adaptive selection. -/
theorem four_excess_identity (action marked : Bool) :
    fourExcess action marked = 4 * skippedMarked action marked + 2 * probedUnmarked action marked := by
  cases action <;> cases marked <;> decide

/-- Finite deterministic schedule, with the noise average taken independently at each step. -/
def scheduleTotal : List (Bool × Bool) → Int
  | [] => 0
  | (a,m)::xs => fourExcess a m + scheduleTotal xs

def countB : List (Bool × Bool) → Int
  | [] => 0
  | (a,m)::xs => skippedMarked a m + countB xs

def countC : List (Bool × Bool) → Int
  | [] => 0
  | (a,m)::xs => probedUnmarked a m + countC xs

theorem deterministic_schedule_identity (xs : List (Bool × Bool)) :
    scheduleTotal xs = 4 * countB xs + 2 * countC xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,m⟩
    simp only [scheduleTotal, countB, countC, four_excess_identity, ih, Int.mul_add]
    omega

end C12.Loss

namespace C12.Loss
/-- Signed contribution of an unmarked probe; it can be negative when its label is one. -/
def signedUnmarkedProbe (action marked observed : Bool) : Int :=
  if !marked && action then (if observed then -1 else 1) else 0

theorem pathwise_excess (action marked noiseOne : Bool) :
    excess action marked (marked || noiseOne) =
      skippedMarked action marked + signedUnmarkedProbe action marked noiseOne := by
  cases action <;> cases marked <;> cases noiseOne <;> decide

/-- On fixed observations, B plus signed contributions equals excess exactly. -/
def pathExcess : List (Bool × Bool × Bool) → Int
  | [] => 0
  | (a,m,y)::xs => excess a m (m || y) + pathExcess xs

def pathB : List (Bool × Bool × Bool) → Int
  | [] => 0
  | (a,m,_)::xs => skippedMarked a m + pathB xs

def pathSigned : List (Bool × Bool × Bool) → Int
  | [] => 0
  | (a,m,y)::xs => signedUnmarkedProbe a m y + pathSigned xs

theorem path_excess_identity (xs : List (Bool × Bool × Bool)) :
    pathExcess xs = pathB xs + pathSigned xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,m,y⟩
    simp only [pathExcess, pathB, pathSigned, pathwise_excess, ih]
    omega
end C12.Loss


namespace C12.Loss
/-- On failure to reach k hits, either all marked positions not hit were
    skipped, or at least n probes contain many unmarked positions. The
    factor two clears the half in B + C/2. -/
theorem failed_hits_count (markedTotal hits skippedMarked unmarkedProbes n k : Nat)
    (positive : 0 < k) (fewHits : hits < k)
    (alternative : markedTotal ≤ skippedMarked + hits ∨ n ≤ unmarkedProbes + hits) :
    min (2 * (markedTotal - (k-1))) (n - (k-1)) ≤
      2 * skippedMarked + unmarkedProbes := by
  rcases alternative with h | h
  · have q : markedTotal - (k-1) ≤ skippedMarked := by omega
    have r : min (2 * (markedTotal - (k-1))) (n - (k-1)) ≤
        2 * (markedTotal - (k-1)) := Nat.min_le_left _ _
    omega
  · have q : n - (k-1) ≤ unmarkedProbes := by omega
    have r : min (2 * (markedTotal - (k-1))) (n - (k-1)) ≤ n - (k-1) :=
      Nat.min_le_right _ _
    omega
end C12.Loss
