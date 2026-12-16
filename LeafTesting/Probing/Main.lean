import LeafTesting.Probing.LeafRoutes

/-!
# Leaf Testing

Fix a finite prior on indexed rows and a list of distinct positions. Input values and
row supports may repeat. The prior and marked positions determine a single maximizing
set before any choice of private coins or learner. The event counts the first n probes,
including the final hit even when its label has not yet been read.
-/

namespace LeafTesting

open C12.Protocol C12.Probe C12.Matrix MeasureTheory

variable {I : Type} [Fintype I] (p : Prior I) (r : I → ℕ → Bool)
  (xs : List ℕ) (nd : xs.Nodup) (n k : ℕ)

include nd

/-- Sum over disjoint prefixes ending immediately before the label of hit k. -/
theorem leaf_testing_via_cuts (hk : 0 < k) : C12.Aux.LeafTesting p r xs n k :=
  C12.Aux.leaf_via_cuts p r xs nd n k hk

/-- Compare the full auxiliary transcript with its pure noise counterpart. -/
theorem leaf_testing_via_ratio : C12.Aux.LeafTesting p r xs n k :=
  C12.Aux.leaf_via_ratio p r xs nd n k

/-- Bound maximal leakage from the hidden row to the set of probed positions. -/
theorem leaf_testing_via_leakage : C12.Aux.LeafTesting p r xs n k :=
  C12.Aux.leaf_via_leakage p r xs nd n k

/-- Apply the interactive Fano inequality with the positive-part divergence. -/
theorem leaf_testing_via_fano : C12.Aux.LeafTesting p r xs n k :=
  C12.Aux.leaf_via_fano p r xs nd n k

/-- Lemma 4. At most k − 1 marked labels affect the probability of reaching hit k. -/
theorem leaf_testing (hk : 1 ≤ k) (_kn : k ≤ n) (_nt : n ≤ xs.length) :
    ∃ s : List ℕ, s.length ≤ n ∧ s.Nodup ∧ s ⊆ xs ∧
      (∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs →
        score p.weight r k u ≤ score p.weight r k s) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (π : Ω → Policy), DecisionFibers (fun q ↦ MeasurableSet {ω | q ω}) π →
        let P := mix (noises xs) μ
        IsProbabilityMeasure P ∧
        (∑ i, p.weight i * P.real (event xs n k π (r i))) ≤
          (4 : ℝ) ^ (k - 1) * score p.weight r k s :=
  leaf_testing_via_cuts p r xs nd n k hk

end LeafTesting
