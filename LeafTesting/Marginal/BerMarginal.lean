import LeafTesting.Marginal.BerBlock
import LeafTesting.Marginal.BerUpper
import LeafTesting.Marginal.MarginalTheorem
namespace C12.Matrix.Ber
open Filter MeasureTheory Marginal C12.Dual
theorem marginal_upper (ν : Measure X) [pr : IsProbabilityMeasure ν] :
    Tendsto (fun T => V T ν / scale T) atTop (nhds 0) := by
  obtain ⟨_,_,_,_,_,_,q⟩ := exact_marginal
  exact (q ν pr).2.2

theorem prop_marginal :
    (∀ ν : Measure X, IsProbabilityMeasure ν →
      Tendsto (fun T => V T ν / scale T) atTop (nhds 0)) ∧
    ∀ r : Nat → ℝ, (∀ T, 0 < T → 0 < r T) →
      Tendsto (fun T => r T / scale T) atTop (nhds 0) →
      ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∃ t : Nat → Nat, StrictMono t ∧
        Tendsto (fun j => V (t j) ν / r (t j)) atTop atTop :=
  ⟨fun ν _ => marginal_upper ν,marginal_lower⟩

theorem no_sqrt :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∃ t : Nat → Nat, StrictMono t ∧
      Tendsto (fun j => V (t j) ν / Real.sqrt (t j)) atTop atTop :=
  marginal_lower (fun T => Real.sqrt T) (fun _ ht => by positivity) sqrt_scale_limit

end C12.Matrix.Ber
