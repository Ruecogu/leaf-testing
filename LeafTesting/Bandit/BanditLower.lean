import LeafTesting.Bandit.BanditPath
open MeasureTheory
namespace C12.Matrix
open Dim
noncomputable def meanCost (b a : Bool) : ℝ :=
  let p : ℝ := if b then 1 else 1/4
  p * chosenCost a true + (1-p) * chosenCost a false

theorem fixed_gap (b : Bool) :
    meanCost b (!b) - meanCost b b = if b then 1/2 else 1/4 := by
  cases b <;> norm_num [meanCost,chosenCost,Bandit.twiceCost]

theorem bandit_pool :
    Countable X ∧ Countable H ∧
    (∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d) ∧
    ∃ T₀ : Nat, ∀ T ≥ T₀, ∃ ν : Measure X, IsProbabilityMeasure ν ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∃ (P : Measure (Trial Scenario Ω)) (data : H → Scenario → Nat → X × Bool),
        InitialLaw T ν μ P data ∧
        ∀ rule : Learner Ω, Admissible rule → ∃ h : H,
          Integrable (fun z ↦ banditDiff T rule h z.coin (data h z.sample)) P ∧
          (127:ℝ)/32768 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
            ∫ z, banditDiff T rule h z.coin (data h z.sample) ∂P := by
  obtain ⟨xc,hc,d,t,main⟩ := thm_pool
  refine ⟨xc,hc,d,t,?_⟩
  intro T ht
  obtain ⟨ν,pr,m⟩ := main T ht
  refine ⟨ν,pr,?_⟩
  intro Ω ms μ prob
  obtain ⟨P,data,law,b⟩ := m Ω μ
  refine ⟨P,data,law,?_⟩
  intro rule hr
  obtain ⟨h,integ,lo⟩ := b rule hr
  refine ⟨h,?_⟩
  simp only [bandit_path,integral_div]
  exact ⟨integ.div_const _,by linarith only [lo]⟩

theorem certificate (ε K m T : ℝ) (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hm : 0 ≤ m) (ht : 0 ≤ T) (h : K*ε ≤ 1) :
    min (ε*T) (K*m) ≤ Real.sqrt (m*T) := by
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  calc
    _ ≤ ε*T*(K*m) := mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)
    _ = K*ε*(m*T) := by ring
    _ ≤ m*T := mul_le_of_le_one_left (by positivity) h
end C12.Matrix
