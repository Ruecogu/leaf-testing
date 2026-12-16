import LeafTesting.LowerBound.BernoulliPool
namespace C12.Matrix.Ber
open Indexed MeasureTheory
theorem lem_table (T : Nat) (ht : start ≤ T) :
    let k := ⌈Real.logb 4 (T : ℝ)⌉₊
    let p := Real.sqrt ((k:ℝ)/T) / 16
    let n := ⌊p*T⌋₊
    (∀ i ∈ rows T, 3*p*(T:ℝ)^3/4 ≤ (hits (tables T i) (cols T):ℝ)) ∧
    (∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ cols T →
       (rowTail (rows T) (fun _ ↦ 1) (tables T) k s:ℝ)/(T:ℝ)^5 ≤ 1/4^(2*k)) ∧
    (∀ u v : List Nat, u.Nodup → u.length = 32 → v.Nodup → v.length = 16 →
      u ⊆ rows T → v ⊆ cols T → (∀ i ∈ u, ∀ j ∈ v, tables T i j = true) → False) := by
  obtain ⟨_,_,q,h⟩ := exact_table T ht
  have tp : (0:ℝ) < T := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < start) ht)
  refine ⟨h,?_,q.forbidden⟩
  intro s l nd sub
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast q.tail s l nd sub

/-- The common table and class are fixed before the public law, learner and target. -/
theorem at_start (T : ℕ) (ht : start ≤ T) :
    Witness T (tables T) ∧ IsProbabilityMeasure (muT T ht) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      InitialLaw T (muT T ht) μ (mix (scenarios T) μ) (initial ht) ∧
      ∀ rule : Learner Ω, Admissible rule → ∃ h : H,
        Integrable (fun z : Trial Scenario Ω => lossDiff T rule h z.coin (initial ht h z.sample))
          (mix (scenarios T) μ) ∧
        (127:ℝ)/16384 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
          ∫ z, lossDiff T rule h z.coin (initial ht h z.sample) ∂mix (scenarios T) μ :=
  ⟨witness T ht,mu_prob T ht,fun _ _ μ _ => ⟨initial_law T ht μ,joint_lower T ht μ⟩⟩
end C12.Matrix.Ber
