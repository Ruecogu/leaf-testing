import LeafTesting.Construction.OriginalRate
namespace C12.Experts
open Upper
noncomputable section
variable {I : Type}

/-- Replay a fixed action sequence, stopping when either list runs out. -/
def finalWeight (γ : ℝ) : List (Round I) → List Bool → (I → ℝ) → I → ℝ
  | (b,y)::l, a::t, w => finalWeight γ l t (nextW w b (γ * hat (rate γ w b) y a))
  | _, _, w => w

def cumulativeGain (γ : ℝ) : List (Round I) → List Bool → (I → ℝ) → I → ℝ
  | (b,y)::l, a::t, w, i =>
    let z := hat (rate γ w b) y a
    digit (b i) * z + cumulativeGain γ l t (nextW w b (γ*z)) i
  | _, _, _, _ => 0

theorem final_weight_exp (γ : ℝ) (l : List (Round I)) (actions : List Bool)
    (w : I → ℝ) (i : I) :
    finalWeight γ l actions w i = w i * Real.exp (γ * cumulativeGain γ l actions w i) := by
  induction l generalizing actions w with
  | nil => simp [finalWeight,cumulativeGain]
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    cases actions with
    | nil => simp [finalWeight,cumulativeGain]
    | cons a t =>
      rw [finalWeight,cumulativeGain,ih]
      simp only [nextW,mul_add,Real.exp_add]
      ring_nf

theorem skip_step (γ : ℝ) (w : I → ℝ) (b : I → Bool) (y : Bool) :
    nextW w b (γ * hat (rate γ w b) y false) = w := by
  funext i
  simp [nextW,hat]

theorem probe_step (γ : ℝ) (w : I → ℝ) (b : I → Bool) (y : Bool) :
    nextW w b (γ * hat (rate γ w b) y true) = nextW w b (γ*sign y/rate γ w b) := by
  simp [hat,mul_div_assoc]

theorem final_good [Nonempty I] (γ : ℝ) (l : List (Round I)) (actions : List Bool)
    (w : I → ℝ) (hw : Good w) : Good (finalWeight γ l actions w) := by
  induction l generalizing actions w with
  | nil => exact hw
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    cases actions with
    | nil => exact hw
    | cons a t =>
      rw [finalWeight]
      exact ih _ _ (weights w hw (Classical.arbitrary I) b _).2.2.2.1

theorem total_ratio [Nonempty I] (w : I → ℝ) (hw : Good w) (b : I → Bool) (z : ℝ) :
    (∑' j, nextW w b z j) / (∑' j, w j) = 1 + fraction w b * (Real.exp z - 1) := by
  have pos : 0 < ∑' j, w j := hw.2.tsum_pos (fun j => (hw.1 j).le)
    (Classical.arbitrary I) (hw.1 _)
  let f := fun j ↦ w j * digit (b j)
  have hf (j : I) : 0 ≤ f j ∧ f j ≤ w j := by
    unfold f
    cases b j <;> simp [digit, (hw.1 j).le]
  have sf : Summable f := Summable.of_nonneg_of_le (fun j ↦ (hf j).1) (fun j ↦ (hf j).2) hw.2
  have step : nextW w b z = fun j ↦ w j + f j * (Real.exp z - 1) := by
    funext j
    unfold nextW f
    cases b j <;> simp [digit]
    ring
  rw [step, hw.2.tsum_add (sf.mul_right _), tsum_mul_right, fraction]
  unfold f
  field_simp

end
end C12.Experts
