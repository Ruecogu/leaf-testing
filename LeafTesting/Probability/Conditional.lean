import LeafTesting.Probability.Experiment

namespace C12.Matrix
open Sampling Adaptive

private theorem scaled_event (T : Nat) (ht : start ≤ T) (h : H)
    (B : X → Bool) (A : X × Bool → Bool) (a : Nat)
    (ha : ∀ y : X, sumFour (fun u ↦ if A (y, Loss.label (predict h y) u) then 1 else 0) =
      a * (if B y then 1 else 0)) :
    oneP T ht h A = (a:ℝ)/4 * inputP T ht B := by
  have e := weighted_scale (cols T) (fun _ ↦ 1)
    (fun c ↦ if B (point ht c) then 1 else 0) a
  simp only [weighted, Nat.one_mul] at e
  unfold oneP inputP
  have g : (fun c ↦ sumFour (fun u ↦ if A (pairAt ht h c u) then 1 else 0)) =
      (fun c ↦ a * (if B (point ht c) then 1 else 0)) := funext fun c ↦ ha (point ht c)
  unfold total
  rw [g, e, Nat.cast_mul]
  rw [div_mul_div_comm, mul_comm (4:ℝ)]

theorem marginal (T : Nat) (ht : start ≤ T) (h : H) (B : X → Bool) :
    oneP T ht h (fun z ↦ B z.1) = inputP T ht B := by
  have e := scaled_event T ht h B (fun z ↦ B z.1) 4 (by
    intro y
    cases hy : B y <;> simp [sumFour, hy])
  norm_num at e
  exact e

noncomputable def singleton (x : X) : X → Bool := by
  classical
  exact fun y ↦ decide (y = x)

theorem conditional (T : Nat) (ht : start ≤ T) (h : H) (x : X)
    (pos : 0 < inputP T ht (singleton x)) :
    oneP T ht h (fun z ↦ singleton x z.1 && z.2) / inputP T ht (singleton x) =
      1/4 + 3/4*(if predict h x then (1:ℝ) else 0) := by
  have e := scaled_event T ht h (singleton x) (fun z ↦ singleton x z.1 && z.2)
    (if predict h x then 4 else 1) (by
      intro y
      by_cases hy : y = x
      · subst y
        simp only [singleton, Bool.true_and, decide_true, ↓reduceIte]
        cases predict h x <;> decide
      · simp [singleton, hy, sumFour])
  rw [e, mul_div_cancel_right₀ _ pos.ne']
  cases predict h x <;> norm_num

end C12.Matrix
