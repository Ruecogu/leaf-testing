import LeafTesting.LowerBound.Loss
namespace C12.Bandit
/-- Twice the bandit cost: action zero costs 1/2; action one costs 1-label. -/
def twiceCost (action label : Bool) : Int :=
  if action then (if label then 0 else 2) else 1

def labelInt (label : Bool) : Int := if label then 1 else 0

theorem loss_cost_identity (action label : Bool) :
    2 * Loss.mistake action label = 2 * twiceCost action label + 2 * labelInt label - 2 := by
  cases action <;> cases label <;> decide

theorem loss_difference (action comparator label : Bool) :
    Loss.mistake action label - Loss.mistake comparator label =
      twiceCost action label - twiceCost comparator label := by
  cases action <;> cases comparator <;> cases label <;> decide

end C12.Bandit
