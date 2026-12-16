import LeafTesting.Information.FanoRange

namespace C12.Probe
noncomputable section
variable {I S : Type} [Fintype I] [Fintype S]

theorem leak_event (p : Prior I) (K : I → S → ℝ) (E : I → S → Bool)
    (nn : ∀ i s, 0 ≤ K i s) (η : ℝ)
    (cap : ∀ s, (∑ i, p.weight i * (if E i s then (1:ℝ) else 0)) ≤ η) :
    successMass p K E ≤ expLeak p K * η := by
  let m := fun s ↦ (positiveRows p).sup' (rows_nonempty p) (fun i ↦ K i s)
  have ub (i : I) (h : 0 < p.weight i) (s : S) : K i s ≤ m s :=
    Finset.le_sup' (fun j ↦ K j s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨j,hj⟩ := rows_nonempty p
  have pos (s : S) := (nn j s).trans (ub j (Finset.mem_filter.mp hj).2 s)
  unfold successMass expLeak
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap s) (pos s))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases (p.nonneg i).eq_or_lt with h|h
  · simp [← h]
  cases E i s
  · simp
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left (ub i h s) (p.nonneg i)

end
end C12.Probe
