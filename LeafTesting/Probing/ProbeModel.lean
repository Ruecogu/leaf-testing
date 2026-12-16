import LeafTesting.LowerBound.PoolTheorem
import LeafTesting.Probing.ProbeStable
open MeasureTheory
noncomputable section
namespace C12.Probe
open Protocol Adaptive Sampling C12.Matrix

def first (xs : List Nat) (n : Nat) (π : Policy) (r : Nat → Bool) (e : Env) :=
  (probePositions (play xs π r e)).take n

def noises (xs : List Nat) := noiseList xs (fun _ ↦ 0)

def score {I : Type} [Fintype I] (w : I → ℝ) (r : I → Nat → Bool) (k : Nat) (s : List Nat) :=
  ∑ i, w i * (indicator (r i) k s : ℝ)

def event {Ω : Type} (xs : List Nat) (n k : Nat) (π : Ω → Policy) (r : Nat → Bool) :
    Set (Trial Env Ω) := {z | k ≤ hits r (first xs n (π z.coin) r z.sample)}

def chance (xs : List Nat) (n k : Nat) (π : Policy) (r g : Nat → Bool) : ℝ :=
  rs (noises xs) (fun e ↦ (indicator r k (first xs n π g e) : ℝ)) / ((noises xs).length:ℝ)

theorem ne (xs : List Nat) : noises xs ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [noises,noise_length]; positivity

end C12.Probe
