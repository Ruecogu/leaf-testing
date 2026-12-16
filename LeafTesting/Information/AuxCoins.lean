import LeafTesting.Information.AuxTheorem
namespace C12.Aux
open Protocol Probe MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]

private theorem split_meas {A : Type} [Countable A] (c : Ω → A)
    (hc : ∀ a, MeasurableSet {ω | c ω = a}) (g : Ω → ℕ)
    (hg : ∀ a, ∃ f : Ω → ℕ, Measurable f ∧ ∀ ω, c ω = a → g ω = f ω) :
    Measurable g := by
  intro s hs
  have eq : g ⁻¹' s = ⋃ a, {ω | c ω = a ∧ g ω ∈ s} := by
    ext ω
    simp
  rw [eq]
  apply MeasurableSet.iUnion
  intro a
  obtain ⟨f,hf,e⟩ := hg a
  have he : {ω | c ω = a ∧ g ω ∈ s} = {ω | c ω = a} ∩ f ⁻¹' s := by
    ext ω
    by_cases h : c ω = a
    · simp [h,e ω h]
    · simp [h]
  rw [he]
  exact (hc a).inter (hf hs)

variable (π : Ω → Policy) (meas : DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) π)
include meas

theorem law_measurable (r : Nat → Bool) (m : Mode) (h n k : Nat) (hist : History)
    (xs : List Nat) (f : History → ℕ) :
    Measurable (fun ω ↦ law r m h n k (compile (π ω) h hist xs) f) := by
  induction h generalizing n k hist xs f with
  | zero => simp only [law]; exact measurable_const
  | succ h ih =>
    by_cases ne : xs = []
    · simp only [compile,dite_eq_left ne,law]; exact measurable_const
    apply split_meas (fun ω => π ω hist xs ne) (meas hist xs ne)
    rintro ⟨⟨p,hp⟩,b⟩
    let rest := xs.erase p
    cases b with
    | false =>
      have z := ih n k (.skip p :: hist) rest (fun l => f (.skip p :: l))
      refine ⟨_, (measurable_of_countable (fun u : ℕ => 4*u)).comp z, ?_⟩
      intro ω e
      simp [compile,ne,e,law,rest]
    | true =>
      let k' := if r p then k-1 else k
      have z := ih (n-1) k' (.probe p false :: hist) rest (fun l => f (.probe p false :: l))
      have o := ih (n-1) k' (.probe p true :: hist) rest (fun l => f (.probe p true :: l))
      let comb := fun u : ℕ × ℕ => if active m n k && r p then 4*u.2 else 3*u.1+u.2
      refine ⟨_, (measurable_of_countable comb).comp (z.prodMk o), ?_⟩
      intro ω e
      simp [compile,ne,e,law,rest,k',comb]

variable {S : Type} [Fintype S] [DecidableEq S] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem channel_integrable (r : Nat → Bool) (m : Mode) (h n k : Nat) (hist : History)
    (xs : List Nat) (out : History → S) (s : S) :
    Integrable (fun ω ↦ channel r m h n k (compile (π ω) h hist xs) out s) μ := by
  have a := law_measurable π meas r m h n k hist xs (fun l => if out l = s then 1 else 0)
  have b := (measurable_of_countable (fun u : ℕ => (u:ℝ)/4^h)).comp a
  refine (integrable_const (μ := μ) (1:ℝ)).mono' b.aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
  intro ω
  let t := compile (π ω) h hist xs
  have nn (j : S) : 0 ≤ channel r m h n k t out j := by unfold channel; positivity
  change ‖channel r m h n k t out s‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (nn s),← channel_norm r m h n k t out]
  exact Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ s)

def avgChannel (r : Nat → Bool) (m : Mode) (h n k : Nat) (hist : History)
    (xs : List Nat) (out : History → S) (s : S) : ℝ :=
  ∫ ω, channel r m h n k (compile (π ω) h hist xs) out s ∂μ

theorem avg_norm (r : Nat → Bool) (m : Mode) (h n k : Nat) (hist : History)
    (xs : List Nat) (out : History → S) :
    ∑ s, avgChannel π μ r m h n k hist xs out s = 1 := by
  unfold avgChannel
  rw [← integral_finsetSum _ (fun s _ => channel_integrable π meas μ r m h n k hist xs out s)]
  simp [channel_norm]

theorem avg_information {I : Type} [Fintype I] (p : Prior I) (r : I → Nat → Bool)
    (h n k : Nat) (hist : History) (xs : List Nat) (out : History → S) :
    let K := fun i => avgChannel π μ (r i) .aux h n k hist xs out
    let R := avgChannel π μ (fun _ => false) .ref h n k hist xs out
    (∀ i, ∑ s, K i s = 1) ∧ (∑ s, R s = 1) ∧
    (∀ i, hockey k (K i) R = 0) ∧ expLeak p K ≤ 4^k ∧
    (∀ E : I → S → Bool, 1-4^k*successMass p (fun _ => R) E ≤ 1-successMass p K E) := by
  intro K R
  have dom (i : I) (s : S) : K i s ≤ 4^k * R s := by
    unfold K R avgChannel
    rw [← integral_const_mul]
    apply integral_mono (channel_integrable π meas μ _ _ _ _ _ _ _ _ _)
      ((channel_integrable π meas μ _ _ _ _ _ _ _ _ _).const_mul _)
    intro ω
    dsimp only [channel]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast dominated (r i) h n k (compile (π ω) h hist xs)
      (fun l => if out l = s then 1 else 0)
  have rn : ∑ s, R s = 1 := avg_norm π meas μ _ _ _ _ _ _ _ _
  exact ⟨fun i => avg_norm π meas μ _ _ _ _ _ _ _ _,rn,
    fun i => hockey_zero _ _ _ (dom i),leakage_bound _ _ _ _ rn (fun i _ => dom i),
    failure_bound _ _ _ _ (fun i _ => dom i)⟩

end
end C12.Aux
