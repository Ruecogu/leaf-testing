import LeafTesting.Probing.Main
import LeafTesting.LowerBound.LeafBlock

/-!
# Main results

The input domain and hypothesis class are fixed across horizons. In the lower bound
the input law may depend on the horizon. Only after a learner is given do we choose
a target, which is fixed before sampling.
-/

namespace LeafTesting

open C12 C12.Protocol C12.Dim C12.Indexed C12.Elim C12.Probe
open C12.Matrix (X start Trial Scenario Learner Admissible rows cols mix)
open C12.Matrix.Ber MeasureTheory Filter
open scoped Classical

/-- Theorem 1. A countable class of dimension at most 20 with a public-pool lower bound. -/
theorem pool_lower_bound :
    Countable X ∧ Countable H ∧
    (∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d) ∧
    ∃ T₀ : Nat, ∀ T ≥ T₀, ∃ ν : Measure X, IsProbabilityMeasure ν ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∃ (P : Measure (Trial Scenario Ω)) (data : H → Scenario → Nat → X × Bool),
        InitialLaw T ν μ P data ∧
        ∀ rule : Learner Ω, Admissible rule → ∃ h : H,
          Integrable (fun z ↦ lossDiff T rule h z.coin (data h z.sample)) P ∧
          (127:ℝ)/16384 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
            ∫ z, lossDiff T rule h z.coin (data h z.sample) ∂P :=
  C12.Matrix.Ber.thm_pool

/-- Corollary 2. Regret bounds for pool, fixed-list and online observation. -/
theorem main_corollary :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d ∧
      ∀ T ≥ start,
      (127:ℝ)/8192 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤ value .pool T ∧
      value .pool T ≤ value .list T ∧
      value .list T ≤ value .online T ∧
      value .online T ≤ Real.sqrt (8*T*Real.log (masks T d).length) ∧
      Real.sqrt (8*T*Real.log (masks T d).length) ≤ 3*Real.sqrt ((d:ℝ)*T*Real.log T) :=
  C12.Matrix.Ber.cor_continuous

/-- Proposition 3. A single rule for targets marking at most m distinct inputs. -/
theorem few_marked_inputs (T m : ℕ) (hm : 1 ≤ m) (ht : m ≤ T) :
    ∃ A : List X → Policy, ∀ (s : Fin T → X) (h : H),
      let x := extendInput s
      (((List.range T).map x).toFinset.filter (fun i ↦ predict h i = true)).card ≤ m →
      excess (List.range T) (A ((List.range T).map x)) (predict h ∘ x) ≤
        5/3 * Real.sqrt ((m:ℝ)*T) :=
  C12.Matrix.Ber.few_rule T m hm ht

/-- Lemma 5. The same table satisfies all three requirements simultaneously. -/
theorem table_exists (T : Nat) (ht : start ≤ T) :
    let k := ⌈Real.logb 4 (T : ℝ)⌉₊
    let p := Real.sqrt ((k:ℝ)/T) / 16
    let n := ⌊p*T⌋₊
    (∀ i ∈ rows T, 3*p*(T:ℝ)^3/4 ≤ (hits (tables T i) (cols T):ℝ)) ∧
    (∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ cols T →
       (rowTail (rows T) (fun _ ↦ 1) (tables T) k s:ℝ)/(T:ℝ)^5 ≤ 1/4^(2*k)) ∧
    (∀ u v : List Nat, u.Nodup → u.length = 32 → v.Nodup → v.length = 16 →
      u ⊆ rows T → v ⊆ cols T → (∀ i ∈ u, ∀ j ∈ v, tables T i j = true) → False) :=
  C12.Matrix.Ber.lem_table T ht

/-- Proposition 6. Each fixed law admits improvement, with no common faster rate. -/
theorem fixed_marginal :
    (∀ ν : Measure X, IsProbabilityMeasure ν →
      Tendsto (fun T ↦ V T ν / C12.Marginal.scale T) atTop (nhds 0)) ∧
    ∀ r : ℕ → ℝ, (∀ T, 0 < T → 0 < r T) →
      Tendsto (fun T ↦ r T / C12.Marginal.scale T) atTop (nhds 0) →
      ∃ ν : Measure X, IsProbabilityMeasure ν ∧
        limsup (fun T ↦ ((V T ν / r T : ℝ) : EReal)) atTop = ⊤ :=
  C12.Matrix.Ber.exp_marginal_limsup

/-- Proposition 7. A target-dependent guarantee and its limitation for the zero target. -/
theorem pointwise_bound :
    (∀ {X H : Type} [MeasurableSpace X] [Nonempty X] [Countable H]
    (predict : H → X → Bool) (_hp : ∀ h, Measurable (predict h))
    (m : Nat → Nat) (_hm : Tendsto m atTop atTop),
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop,
      let f := fun x : Fin T → X ↦ excess (List.range T)
        (strategy T ((List.range T).map (extendInput x))) (predict h ∘ extendInput x)
      (∀ x : Nat → X, excess (List.range T) (strategy T ((List.range T).map x))
        (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1)) ∧
      Measurable f ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        Integrable f (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
        v = ∫ x, f x ∂Measure.pi (fun _ : Fin T ↦ μ)} ≤ 2/3*((m T:ℝ)-1)) ∧
    (∃ (ν : Measure X) (o : H), IsProbabilityMeasure ν ∧ (∀ y, predict o y = false) ∧
      ∀ (Ω : ℕ → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T ↦ D T ν (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T ↦ D T ν (μ T) (A T) o) atTop atTop) :=
  C12.Matrix.Ber.exp_prop_point

/-- The sharp tail bound for one block, including probes interleaved across blocks. -/
theorem block_tail_bound {N T : ℕ} (hn : start ≤ N) (x : ℕ → X)
    (inj : ∀ a < T, ∀ b < T, (x a).val.1 = N → x a = x b → a = b)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Policy) (meas : DecisionFibers (fun q ↦ MeasurableSet {ω | q ω}) π) :
    let k := ⌈Real.logb 4 (N:ℝ)⌉₊
    let n := ⌊Real.sqrt ((k:ℝ)/N)/16*N⌋₊
    let P := mix (noises (List.range T)) μ
    (∑ i : Fin (N^5), (1/(N:ℝ)^5) * P.real
      (event (List.range T) n k π (predict (target hn (i.val+1)) ∘ x))) ≤
        1/(4:ℝ)^(k+1) ∧ 1/(4:ℝ)^(k+1) ≤ 1/(N:ℝ) :=
  C12.Matrix.Ber.leaf_block hn x inj μ π meas

end LeafTesting
