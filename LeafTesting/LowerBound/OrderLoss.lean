import LeafTesting.Protocol.OrderPolicy
import LeafTesting.Protocol.Empirical

namespace C12.Empirical
open OrderPolicy Adaptive Protocol
variable {X Coin : Type}

theorem list_score (a : PublicList X) (x : Nat → X) (y : Nat → Bool) (xs : List Nat) :
    fixedLoss xs (toPool a (xs.map x)) y = score y (playList a x y xs) := by
  unfold fixedLoss play
  rw [list_to_pool_aux]
  simp [playList]

theorem order_weights (coins : List Coin) (cw : Coin → Nat) (a : Coin → Online X)
    (x : Nat → X) (y : Nat → Bool) (xs : List Nat) :
    weighted coins cw (fun c ↦ score y (playOnline (a c) x y xs)) =
      weighted coins cw (fun c ↦ score y (playList (toList (a c)) x y xs)) ∧
    weighted coins cw (fun c ↦ score y (playList (toList (a c)) x y xs)) =
      weighted coins cw (fun c ↦ fixedLoss xs (toPool (toList (a c)) (xs.map x)) y) := by
  simp only [online_to_list, list_score, and_self]

theorem list_weights (coins : List Coin) (cw : Coin → Nat) (a : Coin → PublicList X)
    (x : Nat → X) (y : Nat → Bool) (xs : List Nat) :
    weighted coins cw (fun c ↦ score y (playList (a c) x y xs)) =
      weighted coins cw (fun c ↦ fixedLoss xs (toPool (a c) (xs.map x)) y) := by
  simp only [list_score]

end C12.Empirical
