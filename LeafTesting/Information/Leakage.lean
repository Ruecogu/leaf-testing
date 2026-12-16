import LeafTesting.Probing.ProbeTheorem

namespace C12.Probe
noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

def positiveRows (p : Prior I) : Finset I := Finset.univ.filter (fun i => 0 < p.weight i)

theorem rows_nonempty (p : Prior I) : (positiveRows p).Nonempty := by
  by_contra hn
  have h (i : I) : p.weight i = 0 := by
    apply le_antisymm _ (p.nonneg i)
    exact le_of_not_gt fun hi => hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have := p.normalized
  simp [h] at this

def expLeak (p : Prior I) (K : I → S → ℝ) : ℝ :=
  ∑ s, (positiveRows p).sup' (rows_nonempty p) (fun i => K i s)

theorem leakage_bound (p : Prior I) (k : Nat) (K : I → S → ℝ) (R : S → ℝ)
    (norm : ∑ s, R s = 1) (dom : ∀ i, 0 < p.weight i → ∀ s, K i s ≤ 4^k * R s) :
    expLeak p K ≤ 4^k := by
  calc
    _ ≤ ∑ s, 4^k * R s := by
      apply Finset.sum_le_sum
      intro s _
      exact Finset.sup'_le _ _ (fun i hi => dom i (Finset.mem_filter.mp hi).2 s)
    _ = _ := by rw [← Finset.mul_sum,norm,mul_one]

/-- Finite hockey-stick divergence, including atoms of zero reference mass. -/
def hockey (k : Nat) (P R : S → ℝ) : ℝ := ∑ s, max (P s - 4^k * R s) 0

theorem hockey_zero (k : Nat) (P R : S → ℝ) (dom : ∀ s, P s ≤ 4^k * R s) :
    hockey k P R = 0 := by
  exact Finset.sum_eq_zero fun s _ => max_eq_right (sub_nonpos.mpr (dom s))

def binaryHockey (k : Nat) (q ρ : ℝ) : ℝ :=
  max (q - 4^k*ρ) 0 + max (1-q - 4^k*(1-ρ)) 0

theorem binary_as_hockey (k : Nat) (q ρ : ℝ) :
    binaryHockey k q ρ = hockey k (fun b : Bool => if b then q else 1-q)
      (fun b : Bool => if b then ρ else 1-ρ) := by
  simp [binaryHockey, hockey]

theorem binary_positive (k : Nat) (q ρ : ℝ) (hq : 4^k*ρ < q) :
    binaryHockey k q ρ = q - 4^k*ρ ∧ 0 < binaryHockey k q ρ := by
  have hc : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have h : 1-q - 4^k*(1-ρ) ≤ 0 := by linarith
  rw [binaryHockey, max_eq_left (sub_nonneg.mpr hq.le), max_eq_right h, add_zero]
  exact ⟨rfl, sub_pos.mpr hq⟩

def successMass (p : Prior I) (K : I → S → ℝ) (E : I → S → Bool) : ℝ :=
  ∑ i, p.weight i * ∑ s, if E i s then K i s else 0

/-- Direct event bound at every reference success mass, including zero and the
    range where the claimed failure lower bound is nonpositive. -/
theorem failure_bound (p : Prior I) (k : Nat) (K : I → S → ℝ) (R : S → ℝ)
    (dom : ∀ i, 0 < p.weight i → ∀ s, K i s ≤ 4^k * R s) (E : I → S → Bool) :
    1 - 4^k * successMass p (fun _ => R) E ≤ 1 - successMass p K E := by
  apply sub_le_sub_left
  unfold successMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases (p.nonneg i).eq_or_lt with h | h
  · simp [← h]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  cases E i s <;> simp [dom i h s]

end
end C12.Probe
