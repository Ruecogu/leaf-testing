import LeafTesting.Pointwise.DPolicyPoint
import LeafTesting.Marginal.BerValue

namespace C12.Matrix.Ber
open MeasureTheory Filter Protocol

theorem D_eq_iidD (T : ℕ) (ν : Measure X) [IsProbabilityMeasure ν] (a : List X → Policy)
    (h : H) : D T ν (Measure.dirac ()) (fun _ ↦ a) h = Elim.iidD T a ν (predict h) := by
  change (∫ w, Elim.conditional T a (predict h) w.1
    ∂(Measure.pi (fun _ : Fin T ↦ ν)).prod (Measure.dirac ())) = _
  have meas : Measurable (Elim.conditional T a (predict h)) := measurable_of_countable _
  rw [← integral_map measurable_fst.aemeasurable meas.aestronglyMeasurable,
    Measure.map_fst_prod,measure_univ,one_smul]
  rfl

theorem point_legal_D (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    ∃ A : ℕ → Learner Unit, (∀ T, Admissible (A T) ∧ Elim.stepLegal T (A T ())) ∧
      ∀ h : H, ∀ᶠ T in atTop, sSup {v : ℝ | ∃ ν : Measure X, IsProbabilityMeasure ν ∧
        v = D T ν (Measure.dirac ()) (A T) h} ≤ 2/3*((m T:ℝ)-1) := by
  let _ : Countable H := thm_pool.2.1
  obtain ⟨a,legal,_,bound⟩ := Elim.point_legal predict (fun h ↦ measurable_of_countable _) m hm
  refine ⟨fun T _ ↦ a T,fun T ↦ ⟨?_,legal T⟩,?_⟩
  · intro l hist rem ne c
    exact (Set.to_countable _).measurableSet
  intro h
  filter_upwards [bound h] with T b
  have e : {v : ℝ | ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      v = D T ν (Measure.dirac ()) (fun _ ↦ a T) h} =
      {v : ℝ | ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      v = Elim.iidD T (a T) ν (predict h)} := by
    ext v
    constructor <;> rintro ⟨ν,hν,rfl⟩
    · exact ⟨ν,hν,D_eq_iidD T ν (a T) h⟩
    · exact ⟨ν,hν,(D_eq_iidD T ν (a T) h).symm⟩
  rw [e]
  exact b.2

end C12.Matrix.Ber
