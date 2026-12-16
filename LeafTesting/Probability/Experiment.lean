import LeafTesting.Probability.Integration
namespace C12.Matrix
open Sampling Adaptive
noncomputable section
def inputP (T : Nat) (ht : start ≤ T) (B : X → Bool) : ℝ :=
  (total (cols T) (fun c ↦ if B (point ht c) then 1 else 0) : ℝ) / (T:ℝ)^3

def pairAt {T : Nat} (ht : start ≤ T) (h : H) (c : Nat) (u : Fin 4) : X × Bool :=
  (point ht c, Loss.label (predict h (point ht c)) u)

def oneP (T : Nat) (ht : start ≤ T) (h : H) (B : X × Bool → Bool) : ℝ :=
  (total (cols T) (fun c ↦ sumFour (fun u ↦ if B (pairAt ht h c u) then 1 else 0)) : ℝ) /
    ((T:ℝ)^3*4)

def volume (T : Nat) : ℝ := ((T:ℝ)^3)^T*4^T

def jointP (T : Nat) (ht : start ≤ T) (h : H) (B : Nat → X × Bool → Bool) : ℝ :=
  (total (draws (cols T) T) (fun l ↦ total (noiseList (List.range T) (fun _ ↦ 0))
    (fun e ↦ ((List.range T).map (fun j ↦ if B j (pairAt ht h (atPos l j) (e j))
      then 1 else 0)).prod)) : ℝ) / volume T

end
end C12.Matrix
