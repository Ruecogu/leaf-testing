import LeafTesting.Marginal.BerMarginal
import LeafTesting.Pointwise.BerStarLaw
import Mathlib.Topology.Instances.EReal.Lemmas

namespace C12.Matrix.Ber
open Filter MeasureTheory Marginal

/-- The limsup is taken after real division, in the extended real line. -/
theorem marginal_limsup :
    (∀ ν : Measure X, IsProbabilityMeasure ν →
      Tendsto (fun T => V T ν / scale T) atTop (nhds 0)) ∧
    ∀ r : ℕ → ℝ, (∀ T, 0 < T → 0 < r T) →
      Tendsto (fun T => r T / scale T) atTop (nhds 0) →
      ∃ ν : Measure X, IsProbabilityMeasure ν ∧
        limsup (fun T => ((V T ν / r T : ℝ) : EReal)) atTop = ⊤ := by
  refine ⟨prop_marginal.1,?_⟩
  intro r pos small
  obtain ⟨ν,pr,t,inc,div⟩ := prop_marginal.2 r pos small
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

/-- The deterministic learner can use the same D as the lower bound, with a trivial seed. -/
theorem point_uniform_D (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    ∃ A : ℕ → Learner Unit, (∀ T, Admissible (A T)) ∧
      ∀ h : H, ∀ᶠ T in atTop,
        sSup {v : ℝ | ∃ ν : Measure X, IsProbabilityMeasure ν ∧
          v = D T ν (Measure.dirac ()) (A T) h} ≤ 2/3*((m T:ℝ)-1) := by
  obtain ⟨strategy,q⟩ := point_upper m hm
  let A : ℕ → Learner Unit := fun T _ => strategy T
  have legal (T) : Admissible (A T) := by
    intro l hist rem ne c
    exact (Set.to_countable _).measurableSet
  refine ⟨A,legal,?_⟩
  intro h
  filter_upwards [q h] with T b
  apply csSup_le
  · exact ⟨_,Measure.dirac (Classical.arbitrary X),inferInstance,rfl⟩
  rintro _ ⟨ν,pr,rfl⟩
  have i := C12.Star.excess_int T (act T (A T)) (fun s => legal T _)
    ((Measure.pi (fun _ : Fin T => ν)).prod (Measure.dirac ()))
    (fun s => predict h ∘ Elim.extendInput s)
  have ub := integral_mono i (integrable_const (2/3*((m T:ℝ)-1)))
    (fun w => b.1 (Elim.extendInput w.1))
  rw [integral_const,probReal_univ,one_smul] at ub
  exact ub

end C12.Matrix.Ber
