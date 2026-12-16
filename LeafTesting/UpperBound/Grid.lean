import LeafTesting.Protocol.Regret
import LeafTesting.UpperBound.ExpertQ
open MeasureTheory
noncomputable section
namespace C12.Upper
open C12.Matrix Sampling Dim Regret Protocol
abbrev Mask := List Bool
abbrev Wts := Mask → ℝ
abbrev Tips := Mask → Bool

def digit (b : Bool) : ℝ := if b then 1 else 0
def sign (b : Bool) : ℝ := 2*digit b - 1
def mistake (b y : Bool) : ℝ := if b = y then 0 else 1

def gridAvg (T t : Nat) (f : List Nat → ℝ) : ℝ :=
  rs (draws (List.range T) t) f / ((draws (List.range T) t).length:ℝ)

def pot (M : List Mask) (i : Mask) (w : Wts) : ℝ :=
  Real.log (rs M w) - Real.log (w i)
def share (M : List Mask) (w : Wts) (b : Tips) : ℝ :=
  rs M (fun i ↦ w i * digit (b i)) / rs M w
def update (w : Wts) (b : Tips) (z : ℝ) : Wts :=
  fun i ↦ w i * Real.exp (digit (b i)*z)

def tips (inputs : List X) (m : Mask) :=
  (expert predict (fun _ ↦ True) m inputs).getLast?.getD false

def cut (T : Nat) (γ a : ℝ) := ⌈((1-γ)*a+γ)*T⌉₊
def rate (T : Nat) (γ a : ℝ) := (cut T γ a : ℝ) / T

end C12.Upper
