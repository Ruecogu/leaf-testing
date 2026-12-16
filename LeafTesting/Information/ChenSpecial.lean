import LeafTesting.Information.ChenGate
namespace C12.Probe
noncomputable section
variable {I S : Type} [Fintype I] [Fintype S]

def hinge (k : ℕ) (x : ℝ) := max (x-4^k) 0

theorem hinge_convex (k : ℕ) (x y t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    hinge k 1 = 0 ∧ hinge k (t*x+(1-t)*y) ≤ t*hinge k x+(1-t)*hinge k y := by
  unfold hinge
  constructor
  · exact max_eq_right (sub_nonpos.mpr (one_le_pow₀ (by norm_num)))
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left (x-4^k) (0:ℝ)) ht,
      mul_le_mul_of_nonneg_left (le_max_left (y-4^k) (0:ℝ)) (sub_nonneg.mpr hu)]
  · exact add_nonneg (mul_nonneg ht (le_max_right _ _))
      (mul_nonneg (sub_nonneg.mpr hu) (le_max_right _ _))

/-- The singular term uses the recession slope one of the hinge. -/
theorem hinge_divergence (k : ℕ) (P R : S → ℝ) (pn : ∀ s, 0 ≤ P s) (rn : ∀ s, 0 ≤ R s) :
    hockey k P R = ∑ s, if R s = 0 then P s else R s * hinge k (P s / R s) := by
  unfold hockey
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : R s = 0
  · simp [h,max_eq_left (pn s)]
  simp only [h,↓reduceIte]
  unfold hinge
  rw [mul_max_of_nonneg _ _ (rn s),mul_zero,mul_sub,mul_div_cancel₀ _ h,mul_comm (R s)]

theorem chen_zero (p : Prior I) (k : ℕ) (K : I → S → ℝ) (R : S → ℝ) (E : I → S → Bool)
    (kn : ∀ i, ∑ s, K i s = 1) (nn : ∀ i s, 0 ≤ K i s)
    (rn : ∑ s, R s = 1) (nr : ∀ s, 0 ≤ R s) (hz : ∀ i, hockey k (K i) R = 0) :
    let ρ := successMass p (fun _ ↦ R) E
    let sup := sSup (insert 0 (quantiles p k K E))
    max 0 (1-4^k*ρ) ≤ sup ∧ sup ≤ 1-successMass p K E := by
  intro ρ sup
  have h := chen_bound p k K E kn nn
  have bd : BddAbove (insert 0 (quantiles p k K E)) := by
    refine ⟨1,?_⟩
    rintro _ (rfl|⟨_,_,_,q⟩)
    · norm_num
    exact q.1.2
  have pos : 0 ≤ sup := le_csSup bd (Set.mem_insert _ _)
  refine ⟨max_le pos ?_,h⟩
  by_cases small : 4^k*ρ < 1
  · rw [← delta_sup k ρ small]
    have ne : (deltaRange k ρ).Nonempty := by
      rw [delta_interval]
      exact ⟨0,le_rfl,by linarith⟩
    apply csSup_le ne
    intro δ hδ
    apply le_csSup bd
    refine Or.inr ⟨R,nr,rn,?_⟩
    have rp := prob_event p (fun _ ↦ R) E (fun _ ↦ rn) (fun _ ↦ nr)
    rw [show (∑ i, p.weight i * hockey k (K i) R) = 0 by simp [hz],
      fixed_tests k _ rp.1 rp.2]
    exact hδ
  exact (sub_nonpos.mpr (le_of_not_gt small)).trans pos

end
end C12.Probe
