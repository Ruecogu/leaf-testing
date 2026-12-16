import LeafTesting.Marginal.DCollision
import LeafTesting.LowerBound.DLossMean
namespace C12.Matrix.Ber
open MeasureTheory Protocol Adaptive Marginal Elim
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℕ} (ht : start ≤ T) (x : Fin T → X) (π : Ω → Policy)
    (hp : DecisionFibers (fun p => MeasurableSet {ω | p ω}) π)

def rowMean (T : ℕ) (f : ℕ → ℝ) := rs (rows T) f / ((rows T).length:ℝ)

def onPool (ht : start ≤ T) (x : Fin T → X) (π : Policy) : ℝ :=
  rowMean T (fun i => excess (List.range T) π (predict (target ht i) ∘ extendInput x))

include hp in
theorem onPool_integrable : Integrable (fun ω => onPool ht x (π ω)) μ := by
  let g := fun i ω => excess (List.range T) (π ω) (predict (target ht i) ∘ extendInput x)
  have each (i : ℕ) : Integrable (g i) μ := by
    let f : Ω → Unit × Ω := fun ω => ((),ω)
    have hf : Measurable f := measurable_const.prodMk measurable_id
    have : IsProbabilityMeasure (μ.map f) := by
      constructor
      rw [Measure.map_apply hf MeasurableSet.univ]
      simp
    exact (Star.excess_int T (fun _ => π) (fun _ => hp) (μ.map f)
      (fun _ => predict (target ht i) ∘ extendInput x)).comp_measurable hf
  exact (rs_integral μ (rows T) g each).1.div_const _

def onCounts (ht : start ≤ T) (x : Fin T → X) (π : Policy) : ℝ :=
  rowMean T fun i =>
    let r := predict (target ht i) ∘ extendInput x
    let xs := List.range T
    noiseMean xs (fun e => Counts.bCount r (play xs π r e)) +
      noiseMean xs (fun e => Counts.cCount r (play xs π r e)) / 2

include hp in
theorem eq_count :
    Integrable (fun ω => onCounts ht x (π ω)) μ ∧
    (∫ ω, onPool ht x (π ω) ∂μ) = ∫ ω, onCounts ht x (π ω) ∂μ := by
  have e : onPool ht x = onCounts ht x := by
    funext a
    unfold onPool onCounts
    exact congrArg (rowMean T) (funext fun i =>
      count_expectation _ a (predict (target ht i) ∘ extendInput x) (List.nodup_range))
  rw [← e]
  exact ⟨onPool_integrable μ ht x π hp,rfl⟩

include hp in
theorem eq_fixed (good : x ∉ collision T T ∪ lowRows ht T) :
    (1-1/(T:ℝ))*(probParam T*T/4) ≤ (∫ ω, onPool ht x (π ω) ∂μ) ∧
    (127:ℝ)/8192 * block T ≤ (1-1/(T:ℝ))*(probParam T*T/4) := by
  obtain ⟨k,n,p,_,q⟩ := selected T ht
  have large : (128:ℝ) ≤ T := by exact_mod_cast (show 128 ≤ T from le_trans (by decide) ht)
  constructor
  · have pos : 0 < ((rows T).length:ℝ) := by
      rw [rows,indices_length]
      have : 0 < T := by have := p.large; omega
      positivity
    have h (ω) : (1-1/(T:ℝ))*(probParam T*T/4) ≤ onPool ht x (π ω) := by
      apply (le_div_iff₀ pos).mpr
      rw [mul_comm]
      exact good_row_average ht p q x good _
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const _) (onPool_integrable μ ht x π hp) h
  · have fac : 127/128 ≤ 1-1/(T:ℝ) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<128) large]
    have b := mul_le_mul_of_nonneg_right fac (show 0 ≤ probParam T*T/4 by unfold probParam; positivity)
    rw [(good_rate p).1] at b ⊢
    linarith only [b]
end
end C12.Matrix.Ber
