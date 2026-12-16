import LeafTesting.Information.FanoDPI

namespace C12.Probe
noncomputable section
variable {I S : Type} [Fintype I] [Fintype S]

/-- Equation (10) with its one-sided binary test. -/
def gate (k : ℕ) (ρ δ : ℝ) : ℝ :=
  if ρ ≤ 1-δ then binaryHockey k (1-δ) ρ else 0

theorem gate_formula (k : ℕ) (ρ δ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    gate k ρ δ = max (1-δ-4^k*ρ) 0 := by
  have c : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  unfold gate
  split
  next h =>
    have a := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr hi)
    rw [binaryHockey,max_eq_right (show 1-(1-δ)-4^k*(1-ρ) ≤ 0 by linarith),add_zero]
  next h =>
    exact (max_eq_right (by linarith [mul_le_mul_of_nonneg_right c lo])).symm

def tests (k : ℕ) (ρ D : ℝ) : Set ℝ :=
  {δ | δ ∈ Set.Icc (0:ℝ) 1 ∧ D < gate k ρ δ}

theorem tests_exact (k : ℕ) (ρ D : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (nn : 0 ≤ D) :
    tests k ρ D = Set.Ico 0 (1-4^k*ρ-D) := by
  ext δ
  change (δ ∈ Set.Icc (0:ℝ) 1 ∧ D < gate k ρ δ) ↔ _
  rw [gate_formula k ρ δ lo hi,lt_max_iff,or_iff_left (not_lt.mpr nn)]
  simp only [Set.mem_Icc,Set.mem_Ico]
  have a : 0 ≤ 4^k*ρ := by positivity
  constructor
  · rintro ⟨⟨x,_⟩,h⟩; exact ⟨x,by linarith⟩
  · rintro ⟨x,h⟩; exact ⟨⟨x,by linarith⟩,by linarith⟩

theorem fixed_tests (k : ℕ) (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    tests k ρ 0 = deltaRange k ρ := by
  rw [tests_exact k ρ 0 lo hi le_rfl,sub_zero,delta_interval]

theorem prob_event (p : Prior I) (K : I → S → ℝ) (E : I → S → Bool)
    (kn : ∀ i, ∑ s, K i s = 1) (nn : ∀ i s, 0 ≤ K i s) :
    successMass p K E ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (p.nonneg i)
      (Finset.sum_nonneg (fun s _ ↦ by split <;> simp [nn])))
  · apply le_trans _ p.normalized.le
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (p.nonneg i)
    apply le_trans _ (kn i).le
    exact Finset.sum_le_sum (fun s _ ↦ by split <;> simp [nn])

/-- All reference laws on this finite alphabet, with the event encoded as loss below one. -/
def quantiles (p : Prior I) (k : ℕ) (K : I → S → ℝ) (E : I → S → Bool) : Set ℝ :=
  {δ | ∃ Q : S → ℝ, (∀ s, 0 ≤ Q s) ∧ (∑ s, Q s) = 1 ∧
    δ ∈ tests k (successMass p (fun _ ↦ Q) E) (∑ i, p.weight i * hockey k (K i) Q)}

theorem chen_bound (p : Prior I) (k : ℕ) (K : I → S → ℝ) (E : I → S → Bool)
    (kn : ∀ i, ∑ s, K i s = 1) (nn : ∀ i s, 0 ≤ K i s) :
    sSup (insert 0 (quantiles p k K E)) ≤ 1-successMass p K E := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro δ (rfl | ⟨Q,nq,rq,h⟩)
  · exact sub_nonneg.mpr (prob_event p K E kn nn).2
  obtain ⟨lo,hi⟩ := prob_event p (fun _ ↦ Q) E (fun _ ↦ rq) (fun _ ↦ nq)
  have a := binary_dpi p k K Q E kn rq
  have b := a.trans_lt h.2
  rw [gate_formula _ _ _ lo hi] at b
  have c := le_max_left (successMass p K E - 4^k*successMass p (fun _ ↦ Q) E) 0
  unfold binaryHockey at b
  have z := le_max_right (1-successMass p K E-4^k*(1-successMass p (fun _ ↦ Q) E)) 0
  rcases lt_max_iff.mp b with h|h
  · linarith
  · exact False.elim ((not_lt.mpr (add_nonneg (le_max_right _ _) z)) h)

end
end C12.Probe
