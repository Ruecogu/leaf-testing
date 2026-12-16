import LeafTesting.LowerBound.PoolTheorem

namespace C12.Star
open MeasureTheory

theorem binary_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Nat) (y : Nat → Ω → ℝ) (u : ℝ)
    (binary : ∀ i < T, ∀ ω, y i ω = 0 ∨ y i ω = 1)
    (mean : ∀ i < T, Integrable (y i) μ ∧ (∫ ω, y i ω ∂μ) = u)
    (pair : ∀ i < T, ∀ j < T, i ≠ j → Integrable (fun ω ↦ y i ω * y j ω) μ ∧
      (∫ ω, y i ω * y j ω ∂μ) = u^2) :
    let N := fun ω ↦ ∑ i ∈ Finset.range T, y i ω
    Integrable N μ ∧ (∫ ω, N ω ∂μ) = T*u ∧ Integrable (fun ω ↦ N ω ^ 2) μ ∧
      (∫ ω, N ω ^ 2 ∂μ) ≤ T*u+(T*u)^2 := by
  let R := Finset.range T
  have h (i : Nat) (hi : i ∈ R) := mean i (Finset.mem_range.mp hi)
  have a (i : Nat) (hi : i ∈ R) : Integrable (y i) μ := (h i hi).1
  have b (i : Nat) (hi : i ∈ R) (j : Nat) (hj : j ∈ R) :
      Integrable (fun ω ↦ y i ω * y j ω) μ ∧
      (∫ ω, y i ω * y j ω ∂μ) ≤ (if j = i then u else 0) + u^2 := by
    by_cases e : j = i
    · subst j
      have eq : (fun ω ↦ y i ω * y i ω) = y i := by
        funext ω
        rcases binary i (Finset.mem_range.mp hi) ω with hz | hz <;> simp [hz]
      rw [eq, (h i hi).2, ite_eq_left rfl]
      exact ⟨a i hi, le_add_of_nonneg_right (sq_nonneg _)⟩
    · obtain ⟨p,q⟩ := pair i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) (Ne.symm e)
      exact ⟨p, by rw [q, ite_eq_right e, zero_add]⟩
  have c (i : Nat) (hi : i ∈ R) (j : Nat) (hj : j ∈ R) :
      Integrable (fun ω ↦ y i ω * y j ω) μ := (b i hi j hj).1
  have d (i : Nat) (hi : i ∈ R) :
      Integrable (fun ω ↦ ∑ j ∈ R, y i ω * y j ω) μ := integrable_finsetSum _ (c i hi)
  refine ⟨integrable_finsetSum _ a, ?_, ?_⟩
  · rw [integral_finsetSum _ a]
    calc
      _ = ∑ _i ∈ R, u := Finset.sum_congr rfl (fun i hi ↦ (h i hi).2)
      _ = _ := by simp [R]
  have eq : (fun ω ↦ (∑ i ∈ R, y i ω)^2) = fun ω ↦ ∑ i ∈ R, ∑ j ∈ R, y i ω * y j ω := by
    funext ω
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [eq]
  refine ⟨integrable_finsetSum _ d, ?_⟩
  rw [integral_finsetSum _ d]
  calc
    _ ≤ ∑ _i ∈ R, (u + T*u^2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [integral_finsetSum _ (c i hi)]
      refine (Finset.sum_le_sum (fun j hj ↦ (b i hi j hj).2)).trans_eq ?_
      rw [Finset.sum_add_distrib]
      simp [hi, show R.card = T from Finset.card_range T]
    _ = _ := by simp [R]; ring

end C12.Star
