import LeafTesting.Information.SetLeakage
namespace C12.Aux
open Protocol Probe C12.Matrix MeasureTheory
variable {I : Type} [Fintype I]

def FixedBound (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (n k : ℕ) :=
  ∀ b : ℝ, (∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs → score p.weight r k u ≤ b) →
    ∀ π : Policy, success p r xs n k π ≤ 4^k*b

def PaperProbe (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (n k : ℕ) :=
  ∃ s : List ℕ, s.length ≤ n ∧ s.Nodup ∧ s ⊆ xs ∧
    (∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs →
      score p.weight r k u ≤ score p.weight r k s) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (π : Ω → Policy), DecisionFibers (fun q ↦ MeasurableSet {ω | q ω}) π →
      let P := mix (noises xs) μ
      IsProbabilityMeasure P ∧
      (∑ i, p.weight i * P.real (event xs n k π (r i))) ≤ (4:ℝ)^k * score p.weight r k s

theorem restore (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (n k : ℕ)
    (fixed : FixedBound p r xs n k) : PaperProbe p r xs n k := by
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

theorem via_ratio : PaperProbe p r xs n k := by
  apply restore
  intro b cap π
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rho_le p r xs nd n k π b cap)
    (by positivity : (0:ℝ) ≤ 4^k))
  unfold success rho
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (path_event_ratio _ _ nd π n k) (p.nonneg i)

theorem via_leakage : PaperProbe p r xs n k :=
  restore p r xs n k (fun b cap π ↦ leak_route p r xs nd n k π b cap)

theorem via_fano : PaperProbe p r xs n k :=
  restore p r xs n k (fun b cap π ↦ (fano_route p r xs nd n k π).trans
    (mul_le_mul_of_nonneg_left (rho_le p r xs nd n k π b cap) (by positivity)))

theorem fano_edges (π : Policy) :
    let a := success p r xs n k π
    let b := rho p r xs n k π
    (b = 0 → a = 0) ∧ (1 ≤ 4^k*b → 1-4^k*b ≤ 0 ∧ 0 ≤ 1-a) := by
  intro a b
  obtain ⟨e,_,_,_,_⟩ := transcript_fano p r xs nd n k π
  have nn : 0 ≤ a := by
    unfold a success
    apply Finset.sum_nonneg
    intro i _
    rw [← coupled_event (r i) xs nd π n k]
    exact mul_nonneg (p.nonneg i) (by positivity)
  constructor
  · intro hb
    apply le_antisymm _ nn
    simpa only [b,a,hb,mul_zero] using (show a ≤ 4^k*b from fano_route p r xs nd n k π)
  · intro sat
    refine ⟨sub_nonpos.mpr sat,?_⟩
    obtain ⟨_,_,_,l,u⟩ := transcript_fano p r xs nd n k π
    exact (le_max_left _ _).trans (l.trans u)
end C12.Aux
