import LeafTesting.Marginal.ExpBlock
import LeafTesting.Pointwise.PureExpPoint
import LeafTesting.Integration.BerStatements
import LeafTesting.Marginal.Representative

namespace C12.Matrix.Ber
open MeasureTheory Filter Marginal Elim Protocol
theorem exp_all_blocks : BlockBound := by
  intro N T hn j hj ρ pr off e
  subst T
  have le : Star.weight (j-1) ≤ 1 := by
    unfold Star.weight
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  exact exp_block hn _ le ρ off (block_weight N j hj)

theorem exp_marginal_lower (r : ℕ → ℝ) (hr : ∀ T : ℕ, 0 < T → 0 < r T)
    (little : Tendsto (fun T ↦ r T / scale T) atTop (nhds 0)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∃ t : Nat → Nat, StrictMono t ∧
      Tendsto (fun j => V (t j) μ / r (t j)) atTop atTop :=
  subsequence exp_all_blocks r hr little

theorem exp_marginal_limsup :
    (∀ ν : Measure X, IsProbabilityMeasure ν →
      Tendsto (fun T => V T ν / scale T) atTop (nhds 0)) ∧
    ∀ r : ℕ → ℝ, (∀ T, 0 < T → 0 < r T) →
      Tendsto (fun T => r T / scale T) atTop (nhds 0) →
      ∃ ν : Measure X, IsProbabilityMeasure ν ∧
        limsup (fun T => ((V T ν / r T : ℝ) : EReal)) atTop = ⊤ := by
  obtain ⟨_,_,_,_,_,_,ok⟩ := direct_family
  refine ⟨fun ν pr ↦ (ok ν pr).2,?_⟩
  intro r pos small
  obtain ⟨ν,pr,t,inc,div⟩ := exp_marginal_lower r pos small
  refine ⟨ν,pr,?_⟩
  rw [limsup_eq_iInf_iSup_of_nat]
  apply top_unique
  apply le_iInf
  intro n
  by_contra! h
  obtain ⟨b,lt,_⟩ := EReal.exists_between_coe_real h
  obtain ⟨j,hj,large⟩ := ((inc.tendsto_atTop.eventually (eventually_ge_atTop n)).and
    (div.eventually (eventually_ge_atTop b))).exists
  exact lt.not_ge ((EReal.coe_le_coe large).trans
    (le_iSup_of_le (t j) (le_iSup_of_le hj le_rfl)))

theorem exp_no_sqrt :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      limsup (fun T : ℕ ↦ ((V T ν / Real.sqrt T : ℝ) : EReal)) atTop = ⊤ :=
  exp_marginal_limsup.2 (fun T ↦ Real.sqrt T) (fun _ ht ↦ by positivity) C12.Dual.sqrt_scale_limit

theorem exp_prop_point :
    (∀ {X H : Type} [MeasurableSpace X] [Nonempty X] [Countable H]
    (predict : H → X → Bool) (_hp : ∀ h, Measurable (predict h))
    (m : Nat → Nat) (_hm : Tendsto m atTop atTop),
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop,
      let f := fun x : Fin T → X ↦ excess (List.range T)
        (strategy T ((List.range T).map (extendInput x))) (predict h ∘ extendInput x)
      (∀ x : Nat → X, excess (List.range T) (strategy T ((List.range T).map x))
        (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1)) ∧
      Measurable f ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        Integrable f (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
        v = ∫ x, f x ∂Measure.pi (fun _ : Fin T ↦ μ)} ≤ 2/3*((m T:ℝ)-1)) ∧
    (∃ (ν : Measure X) (o : H), IsProbabilityMeasure ν ∧ (∀ y, predict o y = false) ∧
      ∀ (Ω : ℕ → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => D T ν (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => D T ν (μ T) (A T) o) atTop atTop) :=
  ⟨fun predict hp m hm ↦ point_general predict hp m hm,pure_exp_point_iid⟩

theorem exp_point_D :
    (∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      ∃ A : ℕ → Learner Unit, (∀ T, Admissible (A T)) ∧
      ∀ h : H, ∀ᶠ T in atTop,
        sSup {v : ℝ | ∃ ν : Measure X, IsProbabilityMeasure ν ∧
          v = D T ν (Measure.dirac ()) (A T) h} ≤ 2/3*((m T:ℝ)-1)) ∧
    (∃ (ν : Measure X) (o : H), IsProbabilityMeasure ν ∧ (∀ y, predict o y = false) ∧
      ∀ (Ω : ℕ → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => D T ν (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => D T ν (μ T) (A T) o) atTop atTop) :=
  ⟨point_uniform_D,pure_exp_point_iid⟩

end C12.Matrix.Ber
