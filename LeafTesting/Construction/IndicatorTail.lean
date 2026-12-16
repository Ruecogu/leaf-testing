import LeafTesting.Probability.FinLaw
import LeafTesting.Marginal.ExpTail

namespace C12.Original
noncomputable section
open scoped Classical

def countE {A : Type} (E : A → Prop) {N : ℕ} (x : Fin N → A) : ℝ :=
  ∑ i, if E (x i) then 1 else 0

variable {A : Type} [Fintype A] (P : Law A) (N : ℕ) (E : A → Prop)

private theorem pr_nn : 0 ≤ P.Pr E :=
  Finset.sum_nonneg (fun a _ ↦ mul_nonneg (P.nn a) (by dsimp; split <;> norm_num))

private theorem indicator_mgf (t : ℝ) :
    (iid P N).avg (fun x ↦ Real.exp (t * countE E x)) ≤
      Real.exp (N * (P.Pr E * (Real.exp t - 1))) := by
  let f := fun a ↦ Real.exp (t * (if E a then 1 else 0))
  have id (x : Fin N → A) : Real.exp (t * countE E x) = ∏ i, f (x i) := by
    rw [countE, Finset.mul_sum, Real.exp_sum]
  have one : P.avg f = P.Pr E * (Real.exp t - 1) + 1 := by
    unfold Law.Pr Law.avg
    rw [Finset.sum_mul, ← P.norm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : E a <;> simp [f,ha,P.norm]
    ring
  have nn : 0 ≤ P.avg f :=
    Finset.sum_nonneg (fun a _ ↦ mul_nonneg (P.nn a) (Real.exp_pos _).le)
  simp_rw [id]
  rw [iid_factor P N (fun _ ↦ f),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Real.exp_natCast_mul]
  apply pow_le_pow_left₀ nn
  rw [one]
  exact Real.add_one_le_exp _

private theorem chernoff (F : (Fin N → A) → Prop) (t a c : ℝ)
    (hit : ∀ x, F x → a ≤ t * countE E x)
    (bound : N * (P.Pr E * (Real.exp t - 1)) ≤ c + a) :
    (iid P N).Pr F ≤ Real.exp c := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos a)
  rw [← Real.exp_add]
  refine le_trans ?_ ((indicator_mgf P N E t).trans (Real.exp_le_exp.mpr bound))
  unfold Law.Pr Law.avg
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((iid P N).nn x)
  by_cases hx : F x
  · simpa only [hx, ↓reduceIte,one_mul] using Real.exp_le_exp.mpr (hit x hx)
  · simp [hx,(Real.exp_pos _).le]

theorem lower_tail (d : ℝ) (hd : 0 ≤ d) :
    (iid P N).Pr (fun x => countE E x < (1-d)*P.Pr E*N) ≤
      Real.exp (-P.Pr E*N*d^2/2) := by
  apply chernoff P N E _ (-d) (-d*((1-d)*P.Pr E*N))
  · exact fun x hx => mul_le_mul_of_nonpos_left (le_of_lt hx) (neg_nonpos.mpr hd)
  · linarith only [mul_le_mul_of_nonneg_left (exp_lower d hd)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (pr_nn P E))]

theorem upper_tail (b : ℝ) (hb : 0 ≤ b) (h : b ≤ 1/16) (hq : P.Pr E ≤ b/4) :
    (iid P N).Pr (fun x => b*N < countE E x) ≤ Real.exp (-2*N*(3*b/4)^2) := by
  apply chernoff P N E _ 1 (b*N)
  · intro x hx
    rw [one_mul]
    exact le_of_lt hx
  · have q : P.Pr E * (Real.exp 1 - 1) ≤ b - 2*(3*b/4)^2 := by
      linarith only [hb, hq, mul_le_mul_of_nonneg_left exp_small (pr_nn P E),
        mul_le_mul_of_nonneg_left h hb]
    linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) N)]

end
end C12.Original
