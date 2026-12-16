import LeafTesting.Pointwise.StarLaw
import LeafTesting.Pointwise.ChargeIntegral
namespace C12.Star
open C12.Matrix MeasureTheory Protocol Filter
noncomputable section
def onStar {Ω : Type} (x : Nat → X) (T : Nat) (A : Learner Ω)
    (s : Fin T → Nat) (ω : Ω) := A ω ((List.range T).map (x ∘ extIndex s))

def risk {Ω : Type} [MeasurableSpace Ω] (x : Nat → X) (T : Nat)
    (μ : Measure Ω) (A : Learner Ω) (h : H) :=
  ∫ w, Elim.excess (List.range T) (onStar x T A w.1 w.2)
    (predict h ∘ x ∘ extIndex w.1) ∂trialLaw μ geom T

theorem point_lower :
    ∃ (x : Nat → X) (o : H), Function.Injective x ∧ (∀ y, predict o y = false) ∧
      IsProbabilityMeasure (geom.map x) ∧
      ∀ (Ω : Nat → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => risk x T (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => risk x T (μ T) (A T) o) atTop atTop := by
  obtain ⟨x,h,o,inj,pos,neg⟩ := star_support
  refine ⟨x,o,inj,neg,⟨by rw [Measure.map_apply (measurable_of_countable x) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_⟩
  intro Ω ms μ prob A legal sub
  let π := fun T => onStar x T (A T)
  have hp (T) (s) : DecisionFibers (fun p => MeasurableSet {ω | p ω}) (π T s) := legal T _
  let a := fun T => experiment T extIndex (π T)
  have eq (T) (g : H) :
      risk x T (μ T) (A T) g = ∫ w, charge T (a T)
        (fun z => predict g ∘ x ∘ extIndex z.coin.1) w ∂joint T (μ T) :=
    (charge_integral T extIndex (π T) (hp T) (trialLaw (μ T) geom T)
      (fun s => predict g ∘ x ∘ extIndex s)).symm
  have base (T) : (fun z : Space T (Ω T) => predict o ∘ x ∘ extIndex z.coin.1) = zero := by
    funext z j
    exact neg _
  simp only [eq,base]
  apply divergence (fun T => joint T (μ T)) a (fun i => geom.real {i})
    (fun i => by rw [geom_point]; positivity) (fun T => regular T (μ T) _ (hp T))
  intro i
  have row (T) : (fun z : Space T (Ω T) => predict (h i) ∘ x ∘ extIndex z.coin.1) = mark (a T) i := by
    funext z j
    exact pos i _
  simpa only [eq,row] using sub (h i)
end
end C12.Star
