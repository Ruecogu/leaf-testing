import LeafTesting.Pointwise.PointTheorem
import LeafTesting.Marginal.MarginalTheorem
import LeafTesting.Construction.PaperTable
import LeafTesting.Pointwise.SparseExclude
import LeafTesting.Protocol.StoredLabels
import LeafTesting.UpperBound.OnlineExperts
import LeafTesting.Construction.OriginalRate
import LeafTesting.Bandit.Arrival
import LeafTesting.Protocol.SideFacts
import LeafTesting.Information.AuxCoins

namespace C12.Marginal
open Filter MeasureTheory C12.Matrix

/-- The extended-real limsup is infinite, in threshold form. -/
theorem unbounded_ratio (r : Nat → ℝ) (pos : ∀ T, 0 < T → 0 < r T)
    (small : Tendsto (fun T => r T / scale T) atTop (nhds 0)) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ B : ℝ, ∀ t₀ : Nat, ∃ T ≥ t₀, B < V T ν / r T := by
  obtain ⟨ν,pr,t,inc,h⟩ := marginal_lower r pos small
  refine ⟨ν,pr,fun B t₀ => ?_⟩
  obtain ⟨j,hj,b⟩ := ((eventually_ge_atTop t₀).and (h.eventually (eventually_gt_atTop B))).exists
  exact ⟨t j,hj.trans (inc.id_le j),b⟩
end C12.Marginal

-- The seven numbered statements in manuscript order.
