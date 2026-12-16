import LeafTesting.Pointwise.PointUniform
import LeafTesting.Pointwise.StarSupport
import LeafTesting.Marginal.MarginalScale
namespace C12.Marginal
open MeasureTheory C12.Matrix Protocol
noncomputable section
instance : Nonempty X := ⟨⟨(start,1),le_rfl,by decide,by decide⟩⟩
instance : Countable X :=
  (show Function.Injective (fun x : X ↦ Dim.code x.val) from
    fun _ _ e ↦ Dim.encodePoint_inj e).countable
instance : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
instance : Nonempty H := by obtain ⟨_,_,h,_⟩ := star_support; exact ⟨h⟩

variable {Ω : Type} [MeasurableSpace Ω]

def act (T : Nat) (A : Learner Ω) (s : Fin T → X) (ω : Ω) :=
  A ω ((List.range T).map (Elim.extendInput s))

def D (T : Nat) (ν : Measure X) (μ : Measure Ω) (A : Learner Ω) (h : H) :=
  ∫ w, Elim.excess (List.range T) (act T A w.1 w.2) (predict h ∘ Elim.extendInput w.1)
    ∂(Measure.pi (fun _ : Fin T => ν)).prod μ

def achievable (T : Nat) (ν : Measure X) : Set (H → ℝ) :=
  {f | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Learner Ω), Admissible A ∧ f = D T ν μ A}

def worst (f : H → ℝ) := ⨆ h, f h
def V (T : Nat) (ν : Measure X) := sInf (worst '' achievable T ν)

theorem inhabited (T : Nat) (ν : Measure X) : (achievable T ν).Nonempty := by
  let A : Learner Unit := fun _ _ => Elim.policy []
  refine ⟨_,Unit,inferInstance,Measure.dirac (),inferInstance,A,?_,rfl⟩
  intro l h r ne c
  exact (Set.to_countable _).measurableSet
end
end C12.Marginal
