import LeafTesting.UpperBound.Experts
namespace C12.Experts
open Upper
noncomputable section
variable {I : Type}
abbrev Round (I : Type) := (I → Bool) × Bool

def expect (γ : ℝ) : List (Round I) → (I → ℝ) → (List Bool → ℝ) → ℝ
  | [], _, f => f []
  | (b,y)::l, w, f =>
    let r := rate γ w b
    r*expect γ l (nextW w b (γ*sign y/r)) (fun t => f (true::t)) +
    (1-r)*expect γ l w (fun t => f (false::t))

def total : List (Round I) → List Bool → ℝ
  | (_,y)::l, a::t => mistake a y + total l t
  | _,_ => 0

theorem expect_const (γ : ℝ) (l : List (Round I)) (w : I → ℝ) (c : ℝ) :
    expect γ l w (fun _ => c) = c := by
  induction l generalizing w with
  | nil => rfl
  | cons z l ih => obtain ⟨b,y⟩ := z; simp only [expect,ih]; ring

theorem expect_total (γ : ℝ) (l : List (Round I)) (w : I → ℝ) (c : ℝ) :
    expect γ l w (fun t => c + total l t) = c + loss γ l w := by
  induction l generalizing w c with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    simp only [expect,total,loss,← add_assoc,ih]
    ring
end
end C12.Experts
