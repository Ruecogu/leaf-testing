import LeafTesting.LowerBound.LeafBlock
import LeafTesting.Probing.LeafExact

namespace C12.Aux
open Protocol Probe

theorem leaf_strict_gate (k : ℕ) (ρ q : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (big : 4^(k-1)*ρ < q) (hq : q ≤ 1) :
    binaryHockey (k-1) q ρ = q-4^(k-1)*ρ ∧ 0 < q-4^(k-1)*ρ ∧
    1-q ∈ tests (k-1) ρ 0 := by
  have c : (1:ℝ) ≤ 4^(k-1) := one_le_pow₀ (by norm_num)
  have a : ρ ≤ 1-(1-q) := by linarith [mul_le_mul_of_nonneg_right c lo]
  have eq := gate_formula (k-1) ρ (1-q) lo hi
  rw [gate,ite_eq_left a,sub_sub_cancel,max_eq_left (sub_nonneg.mpr big.le)] at eq
  refine ⟨eq,sub_pos.mpr big,?_⟩
  rw [tests_exact _ _ _ lo hi le_rfl,Set.mem_Ico]
  constructor <;> linarith

/-- At k=1 the auxiliary law is already reference noise. The true law need not be. -/
theorem leaf_boundary :
    let t := compile both 2 [] [0,1]
    let r := fun _ : ℕ ↦ true
    let w := win r 2 1
    law r .actual 2 2 1 t w = law r .aux 2 2 0 t w ∧
    law r .actual 2 2 1 t alt = 16 ∧ law r .aux 2 2 0 t alt = 1 ∧
    law (fun _ ↦ false) .ref 2 2 0 t alt = 1 := by
  decide

end C12.Aux

namespace C12.Matrix.Ber
open Aux Probe

theorem release7 : CommonResults ∧
    ∀ {I : Type} [Fintype I] (p : Prior I) (r : I → ℕ → Bool)
      (xs : List ℕ), xs.Nodup → ∀ n k, 1 ≤ k → k ≤ n → n ≤ xs.length →
      LeafTesting p r xs n k := by
  refine ⟨common_results,?_⟩
  intro I _ p r xs nd n k hk _ _
  exact leaf_via_cuts p r xs nd n k hk

end C12.Matrix.Ber
