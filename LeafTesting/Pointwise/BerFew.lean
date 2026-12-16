import LeafTesting.LowerBound.BernoulliStatement
import LeafTesting.Pointwise.SparseExclude
import LeafTesting.Marginal.MarginalModel
namespace C12.Matrix.Ber
open Protocol Elim
open scoped Classical
theorem prop_few (xs : List Nat) (nd : xs.Nodup) (x : Nat → X) (m : Nat)
    (hm : 1 ≤ m) (hl : m ≤ xs.length) :
    ∃ π : Policy, ∀ h : H,
      ((xs.map x).toFinset.filter (fun i => predict h i = true)).card ≤ m →
      excess xs π (predict h ∘ x) ≤ 5/3 * Real.sqrt ((m:ℝ)*xs.length) := by
  obtain ⟨π,q⟩ := Elim.prop_few xs nd x m hm hl
  exact ⟨π,fun h => q (predict h)⟩

/-- The rule reads a public list and the sparsity budget only. -/
theorem few_rule (T m : ℕ) (hm : 1 ≤ m) (ht : m ≤ T) :
    ∃ A : List X → Policy, ∀ (s : Fin T → X) (h : H),
      let x := extendInput s
      (((List.range T).map x).toFinset.filter (fun i => predict h i = true)).card ≤ m →
      excess (List.range T) (A ((List.range T).map x)) (predict h ∘ x) ≤
        5/3 * Real.sqrt ((m:ℝ)*T) := by
  let read := fun (l : List X) (j : Nat) => l[j]?.getD (Classical.arbitrary X)
  have all (l : List X) := prop_few (List.range T) List.nodup_range (read l) m hm
    (by simpa using ht)
  let A := fun l => Classical.choose (all l)
  refine ⟨A,?_⟩
  intro s h
  let l := (List.range T).map (extendInput s)
  have e : read l = extendInput s := by
    funext j
    by_cases hj : j < T
    · simp [read,l,hj]
    · simp [read,l,extendInput,hj]
  intro x cap
  have b := Classical.choose_spec (all l) h (by rw [e]; exact cap)
  change excess _ (A l) (predict h ∘ read l) ≤ _ at b
  rw [e,List.length_range] at b
  exact b
end C12.Matrix.Ber
