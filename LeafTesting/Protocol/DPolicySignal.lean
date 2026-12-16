import LeafTesting.Pointwise.PointGeneral
import LeafTesting.LowerBound.ExcessInt

namespace C12.Elim
open MeasureTheory Filter Protocol
noncomputable section
variable {X H : Type} [MeasurableSpace X] [Nonempty X]

def publicInput {T : ℕ} (x : Fin T → X) := (List.range T).map (extendInput x)

def stepLegal (T : ℕ) (a : List X → Policy) : Prop :=
  DecisionFibers (fun q ↦ MeasurableSet {x : Fin T → X | q x}) (fun x ↦ a (publicInput x))

def conditional (T : ℕ) (a : List X → Policy) (f : X → Bool) (x : Fin T → X) : ℝ :=
  excess (List.range T) (a (publicInput x)) (f ∘ extendInput x)

def iidD (T : ℕ) (a : List X → Policy) (μ : Measure X) (f : X → Bool) :=
  ∫ x, conditional T a f x ∂Measure.pi (fun _ : Fin T ↦ μ)

/-- The policy is a measurable finite signal followed by arbitrary processing. -/
def finiteSignal (T : ℕ) (a : List X → Policy) : Prop :=
  ∃ (n : ℕ) (σ : (Fin T → X) → Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → Policy), Measurable σ ∧
    ∀ x, a (publicInput x) = g (σ x)

theorem finiteSignal.legal {T : ℕ} {a : List X → Policy}
    (ha : finiteSignal T a) : stepLegal T a := by
  obtain ⟨n,σ,g,hs,eq⟩ := ha
  intro hist rem ne c
  let E := {s : Fin T → Fin n → Bool | g s hist rem ne = c}
  simp_rw [eq]
  exact hs (Set.to_countable E).measurableSet

theorem finiteSignal.cost {T : ℕ} {a : List X → Policy} (ha : finiteSignal T a)
    (f : X → Bool) (hf : Measurable f) :
    Measurable (conditional T a f) ∧ ∀ μ : Measure X, IsProbabilityMeasure μ →
      Integrable (conditional T a f) (Measure.pi (fun _ : Fin T ↦ μ)) := by
  obtain ⟨n,σ,g,hs,eq⟩ := ha
  let bits (x : Fin T → X) (i : Fin T) := f (x i)
  let row (s : Fin T → Bool) (j : ℕ) := if h : j < T then s ⟨j,h⟩ else f (Classical.arbitrary X)
  have hb : Measurable bits := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  let eval := fun s : (Fin T → Fin n → Bool) × (Fin T → Bool) ↦
    excess (List.range T) (g s.1) (row s.2)
  have he : conditional T a f = eval ∘ (fun x ↦ (σ x, bits x)) := by
    funext x
    have roweq : f ∘ extendInput x = row (bits x) := by
      funext j
      simp only [Function.comp_apply, extendInput, row]
      split <;> rfl
    unfold conditional
    rw [eq, roweq]
    rfl
  have hm : Measurable (conditional T a f) := by
    rw [he]
    exact (measurable_of_countable eval).comp (hs.prodMk hb)
  refine ⟨hm,?_⟩
  intro μ _
  apply (integrable_const (T:ℝ)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  unfold conditional
  obtain ⟨l,u⟩ := Star.excess_bounds T (a (publicInput x)) (f ∘ extendInput x)
  rwa [Real.norm_eq_abs,abs_of_nonneg l]

end
end C12.Elim
