import LeafTesting.UpperBound.Grid
open MeasureTheory
namespace C12.Upper
open C12.Matrix Regret OrderPolicy Sampling

theorem grid_risk (T : Nat) (ht : 0<T) (a : List Nat → Online X) :
    (fun g ↦ gridAvg T T (fun l ↦ single T (toPool (toList (a l))) g)) ∈ risks .online T := by
  let ls := draws (List.range T) T
  have ne : ls ≠ [] := by
    apply List.ne_nil_of_length_pos
    unfold ls
    rw [draws_length, List.length_range]
    exact Nat.pow_pos ht
  let rule : Learner (Trial (List Nat) Unit) := fun z ↦ toPool (toList (a z.sample))
  refine ⟨Trial (List Nat) Unit, inferInstance, mix ls (Measure.dirac ()),
    mix_prob ls ne (Measure.dirac ()), rule, ?_, fun z ↦ ⟨a z.sample, rfl⟩, ?_⟩
  · intro xs hist r hr c l
    exact Set.to_countable _ |>.measurableSet
  · intro g
    let f := fun z ↦ single T (rule z) g
    have hm : Measurable f := of_sections f (fun l ↦
      (show Measurable (fun _ : Unit ↦ f ⟨l,()⟩) from measurable_const))
    have hi : ∀ l, Integrable (fun u ↦ f ⟨l,u⟩) (Measure.dirac ()) :=
      fun l ↦ integrable_const (μ := Measure.dirac ()) (f ⟨l,()⟩)
    rw [(mix_integral ls ne (Measure.dirac ()) f hm hi).2]
    change _ = ∫ _ : Unit, gridAvg T T (fun l ↦ single T (toPool (toList (a l))) g) ∂Measure.dirac ()
    rw [integral_const,
      probReal_univ, one_smul]

end C12.Upper
