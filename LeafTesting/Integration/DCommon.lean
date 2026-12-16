import LeafTesting.Integration.InformationPass
import LeafTesting.Dimension.DClass
import LeafTesting.LowerBound.DDetails
import LeafTesting.LowerBound.DLossInput
import LeafTesting.Bandit.DBandFinal
import LeafTesting.Pointwise.DPolicyBer
import LeafTesting.Protocol.DPolicyOnline
import LeafTesting.Pointwise.DNonuniform

namespace C12.Matrix.Ber
open MeasureTheory Dim Filter Marginal Protocol Elim Indexed
open C12.Regret (lower)
open scoped Classical

/-- All statements below use the same chosen table family, evaluation map and domain.
    The three stochastic protocols share muT, initial and the noise/coin experiment. -/
structure CommonResults : Prop where
  countable : Countable X ∧ Countable H
  rates : ∃ d v, 1 ≤ v ∧ v ≤ d ∧ d ≤ 20 ∧
    HasDim predict (fun _ ↦ True) d ∧ HasVC predict (fun _ ↦ True) v ∧
    ∀ T ≥ start, lower T ≤ value .pool T ∧
      value .pool T ≤ value .list T ∧ value .list T ≤ value .online T ∧
      value .online T ≤ 3*Real.sqrt ((d:ℝ)*T*Real.log T)
  probe : ∀ {I : Type} [Fintype I] (p : Probe.Prior I) (r : I → ℕ → Bool)
    (xs : List ℕ), xs.Nodup → ∀ n k, Aux.PaperProbe p r xs n k
  lem_table_claim : ∀ (T : Nat) (_ht : start ≤ T),
    let k := ⌈Real.logb 4 (T : ℝ)⌉₊
    let p := Real.sqrt ((k:ℝ)/T) / 16
    let n := ⌊p*T⌋₊
    (∀ i ∈ rows T, 3*p*(T:ℝ)^3/4 ≤ (hits (tables T i) (cols T):ℝ)) ∧
    (∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ cols T →
       (rowTail (rows T) (fun _ ↦ 1) (tables T) k s:ℝ)/(T:ℝ)^5 ≤ 1/4^(2*k)) ∧
    (∀ u v : List Nat, u.Nodup → u.length = 32 → v.Nodup → v.length = 16 →
      u ⊆ rows T → v ⊆ cols T → (∀ i ∈ u, ∀ j ∈ v, tables T i j = true) → False)
  at_start_claim : ∀ (T : ℕ) (ht : start ≤ T),
    Witness T (tables T) ∧ IsProbabilityMeasure (muT T ht) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      InitialLaw T (muT T ht) μ (mix (scenarios T) μ) (initial ht) ∧
      ∀ rule : Learner Ω, Admissible rule → ∃ h : H,
        Integrable (fun z : Trial Scenario Ω => lossDiff T rule h z.coin (initial ht h z.sample))
          (mix (scenarios T) μ) ∧
        (127:ℝ)/16384 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
          ∫ z, lossDiff T rule h z.coin (initial ht h z.sample) ∂mix (scenarios T) μ
  bandit_pool_claim : ∀ (T : ℕ) (ht : start ≤ T),
    Witness T (tables T) ∧ IsProbabilityMeasure (muT T ht) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      InitialLaw T (muT T ht) μ (mix (scenarios T) μ) (initial ht) ∧
      ∀ A : CostLearner Ω, CostMeas A → ∃ h : H, HasGap h ∧
        Integrable (fun z : Trial Scenario Ω ↦ paidDiff T A h z.coin (initial ht h z.sample))
          (mix (scenarios T) μ) ∧
        (127:ℝ)/32768 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
          ∫ z, paidDiff T A h z.coin (initial ht h z.sample) ∂mix (scenarios T) μ
  bandit_arrival_claim : ∀ (T : ℕ) (ht : start ≤ T),
    Witness T (tables T) ∧ IsProbabilityMeasure (muT T ht) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      InitialLaw T (muT T ht) μ (mix (scenarios T) μ) (initial ht) ∧
      ∀ a : Ω → ArrivalCost, (∀ l h, Measurable (fun ω ↦ a ω l h)) → ∃ h : H, HasGap h ∧
        Integrable (fun z : Trial Scenario Ω ↦ streamDiff T (a z.coin) h (initial ht h z.sample))
          (mix (scenarios T) μ) ∧
        (127:ℝ)/32768 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
          ∫ z, streamDiff T (a z.coin) h (initial ht h z.sample) ∂mix (scenarios T) μ
  stored_labels_claim : ∀ (T : Nat) (_ht : start ≤ T),
    ∃ x : Nat → X, Function.Injective x ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (rule : Learner Ω), Admissible rule →
    ∃ y : X → Bool,
      lower T ≤ ∫ ω, single T (rule ω) (x,y ∘ x) ∂μ
  few_rule_claim : ∀ (T m : ℕ) (_hm : 1 ≤ m) (_ht : m ≤ T),
    ∃ A : List X → Policy, ∀ (s : Fin T → X) (h : H),
      let x := extendInput s
      (((List.range T).map x).toFinset.filter (fun i => predict h i = true)).card ≤ m →
      excess (List.range T) (A ((List.range T).map x)) (predict h ∘ x) ≤
        5/3 * Real.sqrt ((m:ℝ)*T)
  exp_marginal_limsup_claim :
    (∀ ν : Measure X, IsProbabilityMeasure ν →
      Tendsto (fun T => V T ν / scale T) atTop (nhds 0)) ∧
    ∀ r : ℕ → ℝ, (∀ T, 0 < T → 0 < r T) →
      Tendsto (fun T => r T / scale T) atTop (nhds 0) →
      ∃ ν : Measure X, IsProbabilityMeasure ν ∧
        limsup (fun T => ((V T ν / r T : ℝ) : EReal)) atTop = ⊤
  exp_point_D_claim :
    (∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      ∃ A : ℕ → Learner Unit, (∀ T, Admissible (A T)) ∧
      ∀ h : H, ∀ᶠ T in atTop,
        sSup {v : ℝ | ∃ ν : Measure X, IsProbabilityMeasure ν ∧
          v = D T ν (Measure.dirac ()) (A T) h} ≤ 2/3*((m T:ℝ)-1)) ∧
    (∃ (ν : Measure X) (o : H), IsProbabilityMeasure ν ∧ (∀ y, predict o y = false) ∧
      ∀ (Ω : ℕ → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => D T ν (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => D T ν (μ T) (A T) o) atTop atTop)
  general_point : ∀ {X H : Type} [MeasurableSpace X] [Nonempty X] [Countable H]
    (predict : H → X → Bool) (_hp : ∀ h, Measurable (predict h))
    (m : ℕ → ℕ) (_hm : Tendsto m atTop atTop),
    ∃ A : ℕ → List X → Policy, (∀ T, stepLegal T (A T)) ∧
      (∀ T h, Measurable (Elim.conditional T (A T) (predict h)) ∧
        ∀ μ : Measure X, IsProbabilityMeasure μ → Integrable (Elim.conditional T (A T) (predict h))
          (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      ∀ h : H, ∀ᶠ T in atTop,
        (∀ x : ℕ → X, excess (List.range T)
          (A T ((List.range T).map x)) (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1)) ∧
        sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
          v = iidD T (A T) μ (predict h)} ≤ 2/3*((m T:ℝ)-1)
  point_legal_D_claim : ∀ (m : ℕ → ℕ) (_hm : Tendsto m atTop atTop),
    ∃ A : ℕ → Learner Unit, (∀ T, Admissible (A T) ∧ Elim.stepLegal T (A T ())) ∧
      ∀ h : H, ∀ᶠ T in atTop, sSup {v : ℝ | ∃ ν : Measure X, IsProbabilityMeasure ν ∧
        v = D T ν (Measure.dirac ()) (A T) h} ≤ 2/3*((m T:ℝ)-1)

theorem common_results : CommonResults where
  countable := ⟨thm_pool.1,thm_pool.2.1⟩
  rates := by
    obtain ⟨d,l,u,hd,h⟩ := cor_continuous
    obtain ⟨v,a,b,c⟩ := vc_bounds predict _ d l hd
    refine ⟨d,v,a,b,u,hd,c,?_⟩
    intro T ht
    obtain ⟨r,s,t,x,y⟩ := h T ht
    exact ⟨r,s,t,x.trans y⟩
  probe := fun p r xs nd n k => Aux.via_ratio p r xs nd n k
  lem_table_claim := lem_table
  at_start_claim := at_start
  bandit_pool_claim := bandit_pool
  bandit_arrival_claim := bandit_arrival
  stored_labels_claim := stored_labels
  few_rule_claim := few_rule
  exp_marginal_limsup_claim := exp_marginal_limsup
  exp_point_D_claim := exp_point_D
  point_legal_D_claim := point_legal_D
  general_point := Elim.point_legal

end C12.Matrix.Ber
