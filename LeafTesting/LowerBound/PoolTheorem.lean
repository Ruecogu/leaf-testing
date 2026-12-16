import LeafTesting.LowerBound.PoolLaw

open MeasureTheory
noncomputable section
namespace C12.Matrix
open Dim Protocol

/-- Independence on the entire initial sample, before any adaptive reordering.
The cylinder identity is for arbitrary per-coordinate events and coin events. -/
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

/-- Fixed-label replay consumes every position exactly once, counting repetitions
of input values as distinct positions. -/
theorem complete_play {Ω : Type} (T : Nat) (rule : Learner Ω) (ω : Ω)
    (xy : Nat → X × Bool) :
    let xs := List.range T
    let π := rule ω (xs.map (fun j ↦ (xy j).1))
    (processed (Adaptive.play xs π (fun j ↦ (xy j).2) (fun _ ↦ 0))).Perm xs :=
  execute_processes_all _ _ _ _ _ _ (Nat.le_refl _)


/-- The public distribution is chosen before the learner. The joint source of
randomness and the sampling procedure work for every learner on that coin space.
The target is chosen before both the sample and the private draw. -/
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

end C12.Matrix
