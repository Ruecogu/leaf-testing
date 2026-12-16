import LeafTesting.UpperBound.SharpCount
import LeafTesting.UpperBound.Drift
namespace C12.Experts
open Upper
noncomputable section
variable {I : Type}
def Good (w : I → ℝ) := (∀ i, 0 < w i) ∧ Summable w
def potential (w : I → ℝ) (i : I) := Real.log (∑' j, w j) - Real.log (w i)
def fraction (w : I → ℝ) (b : I → Bool) :=
  (∑' i, w i * digit (b i)) / (∑' i, w i)
def nextW (w : I → ℝ) (b : I → Bool) (z : ℝ) :=
  fun i => w i * Real.exp (digit (b i)*z)
def rate (γ : ℝ) (w : I → ℝ) (b : I → Bool) := (1-γ)*fraction w b + γ

def loss (γ : ℝ) : List ((I → Bool) × Bool) → (I → ℝ) → ℝ
  | [], _ => 0
  | (b,y)::l, w =>
    let r := rate γ w b
    r*(mistake true y + loss γ l (nextW w b (γ*sign y/r))) +
    (1-r)*(mistake false y + loss γ l w)
def errors (i : I) (l : List ((I → Bool) × Bool)) :=
  (l.map fun z => mistake (z.1 i) z.2).sum
end
end C12.Experts
