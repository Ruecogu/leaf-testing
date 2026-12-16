import LeafTesting.Integration.Paper
import LeafTesting.Construction.BernoulliTable
import LeafTesting.Marginal.BadList
import LeafTesting.Pointwise.StarMiss
import LeafTesting.Probability.FixedMean
import LeafTesting.Marginal.CutoffBound
import LeafTesting.Information.FanoRange
namespace C12.Aux
open Protocol Probe MeasureTheory
theorem avg_delta {Ω I S : Type} [MeasurableSpace Ω] [Fintype I] [Fintype S] [DecidableEq S]
    (π : Ω → Policy) (meas : DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) π)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Prior I) (r : I → Nat → Bool)
    (h n k : Nat) (hist : History) (xs : List Nat) (out : History → S) (E : I → S → Bool) :
    let K := fun i => avgChannel π μ (r i) .aux h n k hist xs out
    let R := avgChannel π μ (fun _ => false) .ref h n k hist xs out
    let ρ := successMass p (fun _ => R) E
    let f := 1-successMass p K E
    (4^k*ρ < 1 → sSup (deltaRange k ρ) = 1-4^k*ρ ∧ sSup (deltaRange k ρ) ≤ f) ∧
    (ρ = 0 → 1 ≤ f) ∧ 1-4^k*ρ ≤ f := by
  intro K R ρ f
  have z := (avg_information π meas μ p r h n k hist xs out).2.2.1
  have b := finite_fano p k K R E z
  exact ⟨fun h => ⟨delta_sup _ _ h,b.2.1 h⟩,b.2.2⟩
end C12.Aux
