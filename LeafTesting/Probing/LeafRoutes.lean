import LeafTesting.Probing.LeafCut
import LeafTesting.Information.LeafLeak
import LeafTesting.Information.LeafFano
namespace C12.Aux
open Protocol Probe C12.Matrix MeasureTheory
variable {I : Type} [Fintype I]

def LeafFixedBound (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (n k : ℕ) :=
  ∀ b : ℝ, (∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs → score p.weight r k u ≤ b) →
    ∀ π : Policy, success p r xs n k π ≤ 4^(k-1)*b

def LeafTesting (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (n k : ℕ) :=
  ∃ s : List ℕ, s.length ≤ n ∧ s.Nodup ∧ s ⊆ xs ∧
    (∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs →
      score p.weight r k u ≤ score p.weight r k s) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (π : Ω → Policy), DecisionFibers (fun q ↦ MeasurableSet {ω | q ω}) π →
      let P := mix (noises xs) μ
      IsProbabilityMeasure P ∧
      (∑ i, p.weight i * P.real (event xs n k π (r i))) ≤ (4:ℝ)^(k-1) * score p.weight r k s

theorem leaf_restore (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (n k : ℕ)
    (fixed : LeafFixedBound p r xs n k) : LeafTesting p r xs n k := by
  obtain ⟨s,l,d,h,cap⟩ := eta_exists p.weight r xs n k
  refine ⟨s,l,d,h,cap,?_⟩
  intro Ω _ μ _ π meas
  refine ⟨mix_prob _ (ne xs) μ,?_⟩
  have aux := fun i ↦ probe_integral μ xs n k π meas (r i)
  simp only [(fun i ↦ (aux i).2)]
  exact prob_mean μ p.weight (fun i ω ↦ chance xs n k (π ω) (r i) (r i)) _
    (fun i ↦ (aux i).1) (fun ω ↦ fixed _ cap (π ω))

variable (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup) (n k : ℕ)
include nd

theorem leaf_via_ratio : LeafTesting p r xs n k := by
  apply leaf_restore
  intro b cap π
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rho_le p r xs nd n k π b cap)
    (by positivity : (0:ℝ) ≤ 4^(k-1)))
  unfold success rho
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (leaf_path_event_ratio _ _ nd π n k) (p.nonneg i)

theorem leaf_via_leakage : LeafTesting p r xs n k :=
  leaf_restore p r xs n k (fun b cap π ↦ leaf_leak_route p r xs nd n k π b cap)

theorem leaf_via_fano : LeafTesting p r xs n k :=
  leaf_restore p r xs n k (fun b cap π ↦ (leaf_fano_route p r xs nd n k π).trans
    (mul_le_mul_of_nonneg_left (rho_le p r xs nd n k π b cap) (by positivity)))

theorem leaf_via_cuts (hk : 0 < k) : LeafTesting p r xs n k := by
  apply leaf_restore
  intro b cap π
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rho_le p r xs nd n k π b cap)
    (by positivity : (0:ℝ) ≤ 4^(k-1)))
  unfold success rho
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (leaf_row _ _ nd π n k hk) (p.nonneg i)


end C12.Aux
