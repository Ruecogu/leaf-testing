import LeafTesting.Marginal.MarginalValue
import LeafTesting.UpperBound.CorMain
import LeafTesting.Marginal.TailMass
namespace C12.Dual
open Upper C12.Matrix Protocol Sampling Dim
noncomputable section
abbrev State := Bool → Wts
structure Advice where
  M : Bool → List Mask
  g : Bool → ℝ
  side : Nat → Bool
  b : Nat → Tips

def probCut (T : Nat) (a : Advice) (w : State) (j : Nat) :=
  cut T (a.g (a.side j)) (share (a.M (a.side j)) (w (a.side j)) (a.b j))

def changeW (T : Nat) (a : Advice) (w : State) (j : Nat) (y : Bool) : State :=
  Function.update w (a.side j)
    (bump T (a.M (a.side j)) (a.g (a.side j)) (w (a.side j)) (a.b j) y)

def run (T : Nat) (a : Advice) (y : Nat → Bool) :
    List Nat → State → List Nat → ℝ
  | [], _, _ => 0
  | j::js, w, tape =>
    if tape.headD 0 < probCut T a w j then
      mistake true (y j) + run T a y js (changeW T a w j (y j)) tape.tail
    else mistake false (y j) + run T a y js w tape.tail

def wealth (T : Nat) (a : Advice) : History → State
  | [] => fun _ _ => 1
  | .skip _ :: h => wealth T a h
  | .probe j y :: h => changeW T a (wealth T a h) j y

def policy (T : Nat) (a : Advice) (tape : List Nat) : Policy
  | _,[],ne => False.elim (ne rfl)
  | h,p::_,_ => (⟨p,by simp⟩,decide ((tape.drop h.length).headD 0 < probCut T a (wealth T a h) p))

def valPot (a : Advice) (i : Bool → Mask) (w : State) :=
  pot (a.M false) (i false) (w false)/a.g false + pot (a.M true) (i true) (w true)/a.g true

def pointAt (xs : List X) (j : Nat) := xs[j]?.getD (Classical.arbitrary X)
def headMasks (F : Finset X) := masks F.card F.card

def advice (T d : Nat) (F : Finset X) (g : Bool → ℝ) (xs : List X) : Advice := by
  classical
  exact ⟨fun u => if u then masks T d else headMasks F,g,
    fun j => decide (pointAt xs j ∉ F),
    fun j => if pointAt xs j ∉ F then forecast xs j else
      fun m => m[F.toList.idxOf (pointAt xs j)]?.getD false⟩
end
end C12.Dual
