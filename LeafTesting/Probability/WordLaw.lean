import LeafTesting.Marginal.LowCount
import LeafTesting.Construction.IndicatorTail
namespace C12.Original
open MeasureTheory

theorem word_law {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (T : ℕ) (b : X → Bool) (p : ℝ)
    (lo : 0 ≤ p) (hi : p ≤ 1) (he : ν.real {x | b x = true} = p)
    (F : (Fin T → Bool) → Prop) :
    (Measure.pi (fun _ : Fin T => ν)).real {x | F (fun i => b (x i))} =
      (iid (coin p lo hi) T).Pr F := by
  classical
  have atom (a : Bool) : ν.real {x | b x = a} = (coin p lo hi).w a := by
    cases a with
    | true => exact he
    | false =>
      have eq : {x | b x = false} = {x | b x = true}ᶜ := by ext x; simp
      rw [eq,measureReal_compl (Set.to_countable _).measurableSet,probReal_univ,he]
      rfl
  let S := fun w : Fin T → Bool ↦ {x : Fin T → X | F w ∧ (fun i ↦ b (x i)) = w}
  have split : {x : Fin T → X | F (fun i ↦ b (x i))} = ⋃ w, S w := by
    ext x
    simp [S]
  have dis : Pairwise (fun u v ↦ Disjoint (S u) (S v)) := by
    intro u v ne
    exact Set.disjoint_left.mpr (fun _ h g ↦ ne (h.2.symm.trans g.2))
  rw [split, measureReal_iUnion_fintype dis (fun w ↦ (Set.to_countable _).measurableSet)]
  unfold Law.Pr Law.avg
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : F w
  · have rect : S w = Set.univ.pi (fun i ↦ {x | b x = w i}) := by
      ext x
      simp [S,hw,Set.mem_pi,funext_iff]
    rw [rect,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
    simp only [hw,↓reduceIte,mul_one,iid]
    exact Finset.prod_congr rfl (fun i _ ↦ atom (w i))
  · simp [S,hw]

end C12.Original
