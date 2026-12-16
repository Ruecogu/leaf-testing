import LeafTesting.Information.FanoRange

namespace C12.Probe
variable {I S : Type} [Fintype I] [Fintype S]

theorem event_partition (p : Prior I) (K : I → S → ℝ) (E : I → S → Bool) :
    successMass p K E + successMass p K (fun i s ↦ !E i s) =
      ∑ i, p.weight i * ∑ s, K i s := by
  unfold successMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  cases e : E i s <;> simp [e]

theorem event_compl (p : Prior I) (K : I → S → ℝ) (E : I → S → Bool)
    (kn : ∀ i, ∑ s, K i s = 1) :
    successMass p K (fun i s ↦ !E i s) = 1 - successMass p K E := by
  have h := event_partition p K E
  simp only [kn,mul_one,p.normalized] at h
  linarith

theorem hockey_cell (p : Prior I) (k : ℕ) (K : I → S → ℝ) (R : S → ℝ) (E : I → S → Bool) :
    max (successMass p K E - 4^k * successMass p (fun _ ↦ R) E) 0 ≤
      successMass p (fun i s ↦ max (K i s - 4^k * R s) 0) E := by
  unfold successMass
  apply max_le
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm ((4:ℝ)^k), ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro s _
    cases E i s <;> simp
  · apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (p.nonneg i)
    apply Finset.sum_nonneg
    intro s _
    split
    · exact le_max_right _ _
    · exact le_rfl

/-- Binary data processing on the joint row/transcript space. No support
    assumptions on the reference distribution are needed. -/
theorem binary_dpi (p : Prior I) (k : ℕ) (K : I → S → ℝ) (R : S → ℝ) (E : I → S → Bool)
    (kn : ∀ i, ∑ s, K i s = 1) (rn : ∑ s, R s = 1) :
    binaryHockey k (successMass p K E) (successMass p (fun _ ↦ R) E) ≤
      ∑ i, p.weight i * hockey k (K i) R := by
  have h := add_le_add (hockey_cell p k K R E) (hockey_cell p k K R (fun i s ↦ !E i s))
  rw [event_partition, event_compl p K E kn, event_compl p (fun _ ↦ R) E (fun _ ↦ rn)] at h
  exact h

/-- A strict binary-divergence certificate implies failure at least 1-q.
    This also applies to a nonzero average divergence. -/
theorem fano_certificate (p : Prior I) (k : ℕ) (K : I → S → ℝ) (R : S → ℝ) (E : I → S → Bool)
    (kn : ∀ i, ∑ s, K i s = 1) (rn : ∑ s, R s = 1)
    (q : ℝ) (hq : 4^k * successMass p (fun _ ↦ R) E < q)
    (gap : (∑ i, p.weight i * hockey k (K i) R) <
      binaryHockey k q (successMass p (fun _ ↦ R) E)) :
    1-q ≤ 1-successMass p K E := by
  have h := (binary_dpi p k K R E kn rn).trans_lt gap
  rw [(binary_positive k _ _ hq).1] at h
  by_contra! bad
  have hi : 4^k * successMass p (fun _ ↦ R) E < successMass p K E := by linarith
  rw [(binary_positive k _ _ hi).1] at h
  linarith

theorem fano_dpi (p : Prior I) (k : ℕ) (K : I → S → ℝ) (R : S → ℝ) (E : I → S → Bool)
    (kn : ∀ i, ∑ s, K i s = 1) (rn : ∑ s, R s = 1) (hz : ∀ i, hockey k (K i) R = 0) :
    successMass p K E ≤ 4^k * successMass p (fun _ ↦ R) E := by
  let ρ := successMass p (fun _ ↦ R) E
  have z : (∑ i, p.weight i * hockey k (K i) R) = 0 := by simp [hz]
  have edge : binaryHockey k (successMass p K E) ρ ≤ 0 :=
    (binary_dpi p k K R E kn rn).trans_eq z
  change successMass p K E ≤ 4^k * ρ
  by_cases h0 : ρ = 0
  · rw [h0,mul_zero]
    rw [h0] at edge
    by_contra! h
    exact (binary_positive k _ 0 (by simpa using h : 4^k * (0:ℝ) < successMass p K E)).2.not_ge edge
  by_cases h : 4^k * ρ < 1
  · have each : ∀ δ ∈ deltaRange k ρ, δ ≤ 1-successMass p K E := by
      rintro _ ⟨q,hq,_,pos,rfl⟩
      exact fano_certificate p k K R E kn rn q hq (z.trans_lt pos)
    have nonempty : (deltaRange k ρ).Nonempty := by
      rw [delta_interval]
      exact ⟨0,le_rfl,by linarith⟩
    have sup := csSup_le nonempty each
    rw [delta_sup k ρ h] at sup
    linarith
  · by_cases ht : successMass p K E ≤ 1
    · exact ht.trans (le_of_not_gt h)
    · by_contra! fail
      exact (binary_positive k _ _ fail).2.not_ge edge

end C12.Probe
