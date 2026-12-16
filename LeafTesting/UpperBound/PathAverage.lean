import LeafTesting.UpperBound.PathEstimate

namespace C12.Experts
open Upper
variable {I : Type}

theorem expect_mono (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (i : I)
    (l : List (Round I)) (w : I → ℝ) (hw : Good w) (f g : List Bool → ℝ)
    (le : ∀ t, f t ≤ g t) : expect γ l w f ≤ expect γ l w g := by
  induction l generalizing w f g with
  | nil => exact le []
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    obtain ⟨lo,_,hi,_⟩ := valid γ hg hu w hw i b
    have good := (weights w hw i b (γ*sign y/rate γ w b)).2.2.2.1
    rw [expect,expect]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _ good _ _ (fun t => le (true::t))) (hg.le.trans lo))
      (mul_le_mul_of_nonneg_left (ih _ hw _ _ (fun t => le (false::t))) (sub_nonneg.mpr hi))

theorem expect_affine (γ : ℝ) (l : List (Round I)) (w : I → ℝ) (f : List Bool → ℝ)
    (a b : ℝ) : expect γ l w (fun t => a + b*f t) = a + b*expect γ l w f := by
  induction l generalizing w f with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨v,y⟩ := z
    simp only [expect]
    rw [ih _ (fun t => f (true::t)),ih _ (fun t => f (false::t))]
    ring

theorem path_average (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (i : I)
    (l : List (Round I)) (w : I → ℝ) (hw : Good w) :
    expect γ l w (fun t => accum γ i (fun b u g => (b-u)*g) l t w) ≤
      potential w i/γ + γ * expect γ l w (fun t => accum γ i (fun _ u g => u*g^2) l t w) := by
  rw [← expect_affine]
  exact expect_mono γ hg hu i l w hw _ _ (fun t => signed_path γ hg hu i l t w hw)

end C12.Experts
