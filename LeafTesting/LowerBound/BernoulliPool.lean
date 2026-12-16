import LeafTesting.Probability.BernoulliLaw
/- Reuse PublicPlay and PoolTheorem with the Bernoulli prediction class.
   The same input measure, scenario list, measurable learner and mixture apply. -/
open MeasureTheory
noncomputable section
namespace C12.Matrix.Ber
open Sampling Adaptive Protocol Empirical Dim
variable {Ω : Type} [MeasurableSpace Ω]
def lossDiff (T : Nat) (rule : Learner Ω) (h : H) (ω : Ω) (xy : Nat → X × Bool) : ℝ :=
  let xs := List.range T
  let x := fun j ↦ (xy j).1
  let y := fun j ↦ (xy j).2
  (fixedLoss xs (rule ω (xs.map x)) y : ℝ) - errors xs (predict h ∘ x) y

def payoff {T : Nat} (ht : start ≤ T) (rule : Learner Ω) (h : H) (z : Trial Scenario Ω) :=
  lossDiff T rule h z.coin (initial ht h z.sample)
omit [MeasurableSpace Ω] in
theorem payoff_eq {T : Nat} (ht : start ≤ T) (rule : Learner Ω) (i : Nat)
    (s : Scenario) (ω : Ω) :
    payoff ht rule (target ht i) ⟨s,ω⟩ =
      (cost T ht (onColumns ht rule ω) i s.1 s.2 : ℝ) - bench T ht i s.1 s.2 := by
  let r := marks ht i ∘ atPos s.1
  change (fixedLoss (List.range T) (onColumns ht rule ω s.1) (labels r s.2) : ℝ) -
    (Trace.comparator r s.2 (List.range T) : ℝ) = _
  rw [fixedLoss_eq]
  rfl
omit [MeasurableSpace Ω] in
theorem avg_payoff {T : Nat} (ht : start ≤ T) (rule : Learner Ω) (i : Nat) (ω : Ω) :
    rs (scenarios T) (fun s ↦ payoff ht rule (target ht i) ⟨s,ω⟩) /
      ((scenarios T).length:ℝ) = gap T ht (onColumns ht rule ω) i := by
  have e := rs_diff (scenarios T) (fun s ↦ cost T ht (onColumns ht rule ω) i s.1 s.2)
    (fun s ↦ bench T ht i s.1 s.2) 1
  simp only [div_one,scen_total] at e
  simp only [payoff_eq,e,scen_length,gap]

theorem joint_lower (T : Nat) (ht : start ≤ T) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (rule : Learner Ω) (hr : Admissible rule) :
    ∃ h : H, Integrable (payoff ht rule h) (mix (scenarios T) μ) ∧
      rate T ≤ ∫ z, payoff ht rule h z ∂mix (scenarios T) μ := by
  have legal : LegalRandom (onColumns ht rule) := fun l ↦ hr (publicList ht l)
  obtain ⟨i,_,a⟩ := coin_lower μ T ht (onColumns ht rule) legal
  have m : Measurable (payoff ht rule (target ht i)) := by
    apply of_sections
    intro s
    simp only [payoff_eq]
    exact (cost_measurable T ht _ legal i s.1 s.2).sub measurable_const
  have int (s : Scenario) : Integrable (fun ω ↦ payoff ht rule (target ht i) ⟨s,ω⟩) μ := by
    simp only [payoff_eq]
    exact (cost_integrable μ T ht _ legal i s.1 s.2).sub (integrable_const _)
  obtain ⟨hi,eq⟩ := mix_integral (scenarios T) (valid_length T ht) μ _ m int
  refine ⟨target ht i,hi,?_⟩
  rw [eq]
  simpa only [avg_payoff] using a
structure InitialLaw {Ω : Type} [MeasurableSpace Ω] (T : Nat) (ν : Measure X)
    (μ : Measure Ω) (P : Measure (Trial Scenario Ω))
    (data : H → Scenario → Nat → X × Bool) : Prop where
  measurable_coin : Measurable (Trial.coin : Trial Scenario Ω → Ω)
  measurable_data : ∀ h j, Measurable (fun z : Trial Scenario Ω ↦ data h z.sample j)
  normalized : IsProbabilityMeasure P
  coin : ∀ E : Set Ω, MeasurableSet E → P.real {z | z.coin ∈ E} = μ.real E
  independent : ∀ (B : Scenario → Bool) (E : Set Ω), MeasurableSet E →
    P.real {z | B z.sample = true ∧ z.coin ∈ E} = P.real {z | B z.sample = true} * μ.real E
  iid : ∀ h : H, ∃ single : (X × Bool → Bool) → ℝ,
    (∀ i < T, ∀ B, P.real {z | B (data h z.sample i) = true} = single B) ∧
    ∀ (B : Nat → X × Bool → Bool) (E : Set Ω), MeasurableSet E →
      P.real {z | (∀ j < T, B j (data h z.sample j) = true) ∧ z.coin ∈ E} =
        ((List.range T).map (fun j ↦ single (B j))).prod * μ.real E
  inputs : ∀ h i, i < T → ∀ B : X → Bool,
    P.real {z | B (data h z.sample i).1 = true} = ν.real {x | B x = true}
  labels : ∀ h i, i < T → ∀ x : X, 0 < ν.real {x} →
    P.real {z | (data h z.sample i).1 = x ∧ (data h z.sample i).2 = true} / ν.real {x}
      = 1/4 + 3/4*(if predict h x then (1:ℝ) else 0)

theorem initial_law {Ω : Type} [MeasurableSpace Ω] (T : Nat) (ht : start ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    InitialLaw T (muT T ht) μ (mix (scenarios T) μ) (initial ht) := by
  refine ⟨of_sections _ (fun _ ↦ measurable_id),
    fun h j ↦ of_sections _ (fun s ↦ show Measurable (fun _ : Ω ↦ initial ht h s j) from measurable_const),mix_prob _ (valid_length T ht) μ,?_,independent_events ht μ,?_,
    fun h ↦ coord_input ht h μ, fun h ↦ coord_label ht h μ⟩
  · intro E he
    have a := mix_rect _ (valid_length T ht) μ (fun _ ↦ true) E he
    have hp : 0 < (scenarios T).length := List.length_pos_iff.mpr (valid_length T ht)
    have nz : ((scenarios T).length : ℝ) ≠ 0 := by positivity
    simpa [Sampling.total_const,nz] using a
  · intro h
    exact ⟨oneP T ht h,coord_prob ht h μ,joint_cylinder ht h μ⟩
theorem thm_pool :
    Countable X ∧ Countable H ∧
    (∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d) ∧
    ∃ T₀ : Nat, ∀ T ≥ T₀, ∃ ν : Measure X, IsProbabilityMeasure ν ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∃ (P : Measure (Trial Scenario Ω)) (data : H → Scenario → Nat → X × Bool),
        InitialLaw T ν μ P data ∧
        ∀ rule : Learner Ω, Admissible rule → ∃ h : H,
          Integrable (fun z ↦ lossDiff T rule h z.coin (data h z.sample)) P ∧
          (127:ℝ)/16384 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
            ∫ z, lossDiff T rule h z.coin (data h z.sample) ∂P := by
  have xc : Function.Injective (fun x : X ↦ code x.val) := fun _ _ e ↦ encodePoint_inj e
  have hc : Function.Injective (encodeHyp : H → Nat) := fun _ _ e ↦ encodeHyp_inj e
  refine ⟨xc.countable,hc.countable,dimension,start,?_⟩
  intro T ht
  refine ⟨muT T ht,mu_prob T ht,?_⟩
  intro Ω _ μ _
  exact ⟨mix (scenarios T) μ,initial ht,initial_law T ht μ,joint_lower T ht μ⟩
end C12.Matrix.Ber
