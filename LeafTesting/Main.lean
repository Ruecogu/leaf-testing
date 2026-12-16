import LeafTesting.Statements
import LeafTesting.Integration.LeafRelease

namespace LeafTesting

open C12.Probe C12.Matrix.Ber

/-- Joint witness for the class, its applications, and the strengthened probing bound. -/
theorem joint_results : CommonResults ∧
    ∀ {I : Type} [Fintype I] (p : Prior I) (r : I → ℕ → Bool)
      (xs : List ℕ), xs.Nodup → ∀ n k, 1 ≤ k → k ≤ n → n ≤ xs.length →
      C12.Aux.LeafTesting p r xs n k :=
  C12.Matrix.Ber.release7

end LeafTesting
