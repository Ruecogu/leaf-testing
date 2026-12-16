import LeafTesting.LowerBound.AdaptiveLoss
import LeafTesting.Probing.IndexedEta
namespace C12.Adaptive
open Protocol Indexed
variable (xs : List Nat) (a : Env) (π : Policy) (r : Nat → Bool)

def bad (n k : Nat) (e : Env) := indicator r k ((probes xs π r e).take n)

theorem mono (f g : Env → Nat) (le : ∀ e, f e ≤ g e) :
    productSum xs a f ≤ productSum xs a g := by
  induction xs generalizing a with
  | nil => exact le _
  | cons p ps ih =>
    simp only [productSum, sumFour]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _) (ih _)) (ih _)) (ih _)

theorem per_row (nd : xs.Nodup) (n k d : Nat) (hk : 0 < k)
    (uniform : d ≤ min (2 * (hits r xs - (k-1))) (n - (k-1))) :
    2 * productSum xs a (fun e ↦ Trace.comparator r e xs) + 4^xs.length * d ≤
      2 * productSum xs a (fun e ↦ Trace.learner r e (play xs π r e)) +
      d * productSum xs a (bad xs π r n k) := by
  have q := mono xs a (fun _ ↦ d)
    (fun e ↦ cost r (play xs π r e) + d * bad xs π r n k e) (by
      intro e
      unfold bad indicator
      split
      · simp
      next h => simpa only [cost, play, Nat.mul_zero, Nat.add_zero] using
          Nat.le_trans uniform (Counts.execute_failure_bound π r e xs n k hk (Nat.lt_of_not_ge h)))
  rw [productSum_constant, add, scale] at q
  rw [adaptive_loss xs a π r nd, Nat.add_assoc]
  exact Nat.add_le_add_left q _


variable {I : Type} (is : List I) (w : I → Nat) (rows : I → Nat → Bool)

def base := weighted is w (fun i ↦ productSum xs a (fun e ↦ Trace.comparator (rows i) e xs))
def risk := weighted is w (fun i ↦ productSum xs a
    (fun e ↦ Trace.learner (rows i) e (play xs π (rows i) e)))

theorem fixed_pool (nd : xs.Nodup) (n k d cap : Nat) (hk : 0 < k)
    (uniform : ∀ i ∈ is, d ≤ min (2 * (hits (rows i) xs - (k-1))) (n - (k-1)))
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ xs →
      rowTail is w rows k s ≤ cap) :
    2 * base xs a is w rows +
      d * (4^xs.length * weighted is w (fun _ ↦ 1) - 4^(k-1) * (cap * 4^xs.length)) ≤
    2 * risk xs a π is w rows := by
  have legal := compile_legal π xs.length [] xs [] xs nd (by simp) (by simp)
  have b := indexed_tree_bound_on_pool is w rows xs nd a n k cap
    (compile π xs.length [] xs) legal.1 legal.2 hk tail
  have eq (i : I) (e : Env) := Audit.horizon_prefix xs (rows i) e
    (compile π xs.length [] xs) n legal.1 legal.2
  have bh : weighted is w (fun i ↦ productSum xs a (bad xs π (rows i) n k)) ≤
      4^(k-1) * (cap * 4^xs.length) := by
    unfold bad
    simpa only [ probes, play, execute_tree_agree, eq] using b
  have q := weighted_mono is w
    (fun i ↦ 2 * productSum xs a (fun e ↦ Trace.comparator (rows i) e xs) + 4^xs.length * d)
    (fun i ↦ 2 * productSum xs a (fun e ↦ Trace.learner (rows i) e (play xs π (rows i) e)) +
      d * productSum xs a (bad xs π (rows i) n k))
    (fun i hi ↦ per_row xs a π (rows i) nd n k d hk (uniform i hi))
  rw [weighted_add, weighted_add, weighted_scale, weighted_const, weighted_scale, weighted_scale] at q
  have nn := weighted_mono is w
    (fun i ↦ 2 * productSum xs a (fun e ↦ Trace.comparator (rows i) e xs))
    (fun i ↦ 2 * productSum xs a (fun e ↦ Trace.learner (rows i) e (play xs π (rows i) e)))
    (by intro i _; rw [adaptive_loss xs a π (rows i) nd]; exact Nat.le_add_right _ _)
  rw [weighted_scale, weighted_scale] at nn
  rw [Nat.mul_comm (4^xs.length) d, Nat.mul_assoc d] at q
  have le := Nat.mul_le_mul_left d bh
  unfold base risk
  rw [Nat.mul_sub]
  omega

theorem fixed_pool_coins {Coin : Type} (coins : List Coin) (cw : Coin → Nat)
    (pol : Coin → Policy) (nd : xs.Nodup) (n k d cap : Nat) (hk : 0 < k)
    (uniform : ∀ i ∈ is, d ≤ min (2 * (hits (rows i) xs - (k-1))) (n - (k-1)))
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ xs →
      rowTail is w rows k s ≤ cap) :
    (2 * base xs a is w rows +
      d * (4^xs.length * weighted is w (fun _ ↦ 1) - 4^(k-1) * (cap * 4^xs.length))) *
      weighted coins cw (fun _ ↦ 1) ≤
      2 * weighted coins cw (fun c ↦ risk xs a (pol c) is w rows) := by
  rw [← weighted_const coins cw, ← weighted_scale coins cw]
  exact weighted_mono coins cw _ _ (fun c _ ↦
    fixed_pool xs a (pol c) is w rows nd n k d cap hk uniform tail)

end C12.Adaptive
