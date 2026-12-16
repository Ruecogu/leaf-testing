import LeafTesting.LowerBound.FixedPool
namespace C12.Adaptive
variable {I X : Type}

theorem extract (is : List I) (w f g : I → Nat)
    (pos : 0 < weighted is w (fun _ ↦ 1))
    (avg : weighted is w f ≤ weighted is w g) :
    ∃ i ∈ is, 0 < w i ∧ f i ≤ g i := by
  apply Classical.byContradiction
  intro no
  have h := weighted_mono is w (fun i ↦ g i + (if w i = 0 then 0 else 1))
    (fun i ↦ if w i = 0 then g i else f i) (by
      intro i hi
      split
      · simp
      next ne => exact Nat.lt_of_not_ge (fun le ↦ no ⟨i,hi,Nat.pos_of_ne_zero ne,le⟩))
  rw [weighted_add] at h
  have z (u v : I → Nat) :
      weighted is w (fun i ↦ if w i = 0 then u i else v i) = weighted is w v := by
    unfold weighted
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    by_cases h0 : w i = 0 <;> simp [h0]
  rw [z (fun _ ↦ 0) (fun _ ↦ 1), z g f] at h
  omega

/-- Choose one index after averaging over all samples, including private coins. -/
theorem fixed_index (is : List I) (w : I → Nat) (samples : List X) (v : X → Nat)
    (baseline loss : I → X → Nat) (gain : X → Nat)
    (pos : 0 < weighted is w (fun _ ↦ 1))
    (bound : ∀ x ∈ samples, weighted is w (fun i ↦ baseline i x) + gain x ≤
      weighted is w (fun i ↦ loss i x)) :
    ∃ i ∈ is, 0 < w i ∧
      weighted is w (fun _ ↦ 1) * weighted samples v (baseline i) + weighted samples v gain ≤
      weighted is w (fun _ ↦ 1) * weighted samples v (loss i) := by
  have q := weighted_mono samples v _ _ bound
  rw [weighted_add, weighted_swap, weighted_swap samples is] at q
  apply extract is w _ _ pos
  rw [weighted_add, weighted_scale, weighted_const is w (weighted samples v gain), weighted_scale]
  rw [Nat.mul_comm (weighted samples v gain), ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ q
end C12.Adaptive

namespace C12.Adaptive
open Protocol Indexed
/-- X encodes the public list and the fixed private tape, never the label noise.
    The row index remains common across all x. -/
theorem pool_target {I X : Type} (is : List I) (w : I → Nat) (samples : List X)
    (v : X → Nat) (coords : List Nat) (nd : coords.Nodup) (a : Env)
    (marked : X → I → Nat → Bool) (policy : X → Policy)
    (n k : Nat) (hk : 0 < k) (d cap : X → Nat)
    (pos : 0 < weighted is w (fun _ ↦ 1))
    (uniform : ∀ x ∈ samples, ∀ i ∈ is,
      d x ≤ min (2 * (hits (marked x i) coords - (k-1))) (n - (k-1)))
    (tail : ∀ x ∈ samples, ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ coords →
      rowTail is w (marked x) k s ≤ cap x) :
    ∃ i ∈ is, 0 < w i ∧
      weighted is w (fun _ ↦ 1) * weighted samples v (fun x ↦
        2 * productSum coords a (fun e ↦ Trace.comparator (marked x i) e coords)) +
      weighted samples v (fun x ↦ d x * (4^coords.length * weighted is w (fun _ ↦ 1) -
        4^(k-1) * (cap x * 4^coords.length))) ≤
      weighted is w (fun _ ↦ 1) * weighted samples v (fun x ↦
        2 * productSum coords a (fun e ↦ Trace.learner (marked x i) e
          (play coords (policy x) (marked x i) e))) := by
  apply fixed_index is w samples v
    (fun i x ↦ 2 * productSum coords a (fun e ↦ Trace.comparator (marked x i) e coords))
    (fun i x ↦ 2 * productSum coords a (fun e ↦ Trace.learner (marked x i) e
      (play coords (policy x) (marked x i) e))) _ pos
  intro x hx
  rw [weighted_scale, weighted_scale]
  exact fixed_pool coords a (policy x) is w (marked x) nd n k (d x) (cap x) hk
    (uniform x hx) (tail x hx)

end C12.Adaptive

namespace C12.Adaptive
open Protocol Indexed

/-- Inputs may repeat. The hidden target depends on the row index alone. -/
theorem common_target {I X U Coin : Type} (is : List I) (w : I → Nat)
    (samples : List (X × Coin)) (v : X × Coin → Nat)
    (coords : List Nat) (nd : coords.Nodup) (a : Env)
    (inputs : X → Nat → U) (hyp : I → U → Bool) (rule : X → Coin → Policy)
    (n k : Nat) (hk : 0 < k) (d cap : X → Nat)
    (pos : 0 < weighted is w (fun _ ↦ 1))
    (uniform : ∀ x ∈ samples, ∀ i ∈ is,
      d x.1 ≤ min (2 * (hits (hyp i ∘ inputs x.1) coords - (k-1))) (n - (k-1)))
    (tail : ∀ x ∈ samples, ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ coords →
      rowTail is w (fun i ↦ hyp i ∘ inputs x.1) k s ≤ cap x.1) :
    ∃ i ∈ is, 0 < w i ∧
      weighted is w (fun _ ↦ 1) * weighted samples v (fun x ↦
        2 * productSum coords a (fun e ↦ Trace.comparator (hyp i ∘ inputs x.1) e coords)) +
      weighted samples v (fun x ↦ d x.1 * (4^coords.length * weighted is w (fun _ ↦ 1) -
        4^(k-1) * (cap x.1 * 4^coords.length))) ≤
      weighted is w (fun _ ↦ 1) * weighted samples v (fun x ↦
        2 * productSum coords a (fun e ↦ Trace.learner (hyp i ∘ inputs x.1) e
          (play coords (rule x.1 x.2) (hyp i ∘ inputs x.1) e))) :=
  pool_target is w samples v coords nd a (fun x i ↦ hyp i ∘ inputs x.1)
    (fun x ↦ rule x.1 x.2) n k hk (fun x ↦ d x.1) (fun x ↦ cap x.1) pos uniform tail

end C12.Adaptive
