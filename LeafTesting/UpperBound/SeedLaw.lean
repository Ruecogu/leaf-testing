import LeafTesting.Probability.FinLaw
namespace C12.Original.Law
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] (P : Law A) (Q : Law B)
def pair : Law (A × B) where
  w z := P.w z.1 * Q.w z.2
  nn z := mul_nonneg (P.nn _) (Q.nn _)
  norm := by simp [Fintype.sum_prod_type,← Finset.mul_sum,Q.norm,P.norm]
def branch (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : Law (A ⊕ B) where
  w := Sum.elim (fun a => p*P.w a) (fun b => (1-p)*Q.w b)
  nn z := by
    cases z
    · exact mul_nonneg hp.1 (P.nn _)
    · exact mul_nonneg (sub_nonneg.mpr hp.2) (Q.nn _)
  norm := by simp [Fintype.sum_sum_type,← Finset.mul_sum,P.norm,Q.norm]
theorem pair_left (f : A → ℝ) :
    (P.pair Q).avg (fun z => f z.1) = P.avg f := by
  simp only [avg,pair,Fintype.sum_prod_type]
  simp [← Finset.sum_mul,← Finset.mul_sum,Q.norm]
theorem pair_right (f : B → ℝ) :
    (P.pair Q).avg (fun z => f z.2) = Q.avg f := by
  simp only [avg,pair,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,P.norm,one_mul]
theorem branch_avg (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (f : A ⊕ B → ℝ) :
    (P.branch Q p hp).avg f = p*P.avg (fun a => f (.inl a)) + (1-p)*Q.avg (fun b => f (.inr b)) := by
  simp [branch,avg,Fintype.sum_sum_type,mul_assoc,Finset.mul_sum]
theorem avg_shift (f : A → ℝ) (c : ℝ) : P.avg (fun a => c + f a) = c + P.avg f := by
  simp [avg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,P.norm]
end
end C12.Original.Law
