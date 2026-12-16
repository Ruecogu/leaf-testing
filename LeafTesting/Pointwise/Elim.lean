import LeafTesting.LowerBound.AdaptiveLoss
namespace C12.Elim
open Protocol Adaptive
abbrev Rule := Nat → Bool
def zeros : History → Nat
  | [] => 0
  | .probe _ false :: t => 1 + zeros t
  | _ :: t => zeros t
def survivors (cs : List Rule) : History → List Rule
  | [] => cs
  | .probe p false :: h => (survivors cs h).filter (fun f => !f p)
  | _ :: h => survivors cs h
def policy (cs : List Rule) : Policy
  | _, [], ne => False.elim (ne rfl)
  | h, p :: _, _ => (⟨p, by simp⟩, (survivors cs h).any (fun f => f p))
end C12.Elim
