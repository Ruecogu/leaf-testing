import LeafTesting.UpperBound.ExpertSeed

namespace C12.Panels
open Experts Upper MeasureTheory

/-- A single online algorithm works across inputs. For each input list the
finite seed space and plans are fixed before labels and comparator are chosen. -/
theorem individual_seed {X I : Type} [Nonempty I]
    (b : I → X → Bool) (p : I → ℝ) (hp : Good p) (s : (∑' i, p i) = 1)
    (T : Nat) (ht : 0 < T) :
    ∃ a : Algorithm X (Weights I), ∀ xs : List X, xs.length = T →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : MeasurableSpace Ω) (_ : MeasurableSingletonClass Ω)
        (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (t : Ω → Plan),
        (∀ z, Valid T (t z)) ∧
        ∀ l : List (X × Bool), l.map Prod.fst = xs →
          let L := fun z ↦ cost (l.map Prod.snd) (play (t z) (l.map Prod.snd))
          Integrable L μ ∧ (∫ z, L z ∂μ) = expected a l ⟨p,hp⟩ ∧
          ∀ i : I, let B := (l.map (fun z => mistake (b i z.1) z.2)).sum
            Integrable (fun z ↦ L z - B) μ ∧
            (∫ z, L z - B ∂μ) ≤ (2+Real.log (1/p i))*Real.sqrt T := by
  obtain ⟨a,h⟩ := individual b p hp s T ht
  refine ⟨a,?_⟩
  intro xs len
  let D := sample a xs ⟨p,hp⟩
  let _ : MeasurableSpace D.A := ⊤
  have ms : MeasurableSingletonClass D.A := ⟨fun _ ↦ trivial⟩
  have prob := D.law.measure_prob
  refine ⟨D.A,D.fin,inferInstance,ms,D.law.measure,prob,D.tree,?_,?_⟩
  · exact len ▸ full_sample a xs ⟨p,hp⟩
  intro l hl L
  have hi : Integrable L D.law.measure := by
    unfold Original.Law.measure
    apply integrable_finsetSum_measure.mpr
    intro z _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have eq : (∫ z, L z ∂D.law.measure) = expected a l ⟨p,hp⟩ := by
    rw [D.law.mean_eq]
    have e := sample_cost a l ⟨p,hp⟩
    rw [hl] at e
    exact e
  refine ⟨hi,eq,?_⟩
  intro i B
  refine ⟨hi.sub (integrable_const B),?_⟩
  rw [integral_sub hi (integrable_const B),eq,integral_const,probReal_univ,one_smul]
  exact h l (by rw [← len,← hl,List.length_map]) i

end C12.Panels
