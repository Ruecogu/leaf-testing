import LeafTesting.Pointwise.StarLaw
import LeafTesting.Probability.WordLaw
import LeafTesting.Pointwise.MissProbability
namespace C12.Star
open Protocol Adaptive C12.Matrix Probe MeasureTheory Original
variable {Ω : Type} [MeasurableSpace Ω] (T : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : (Fin T → Nat) → Ω → Policy)

omit [MeasurableSpace Ω] in
theorem count_word (i : ℕ) (w : Space T Ω) :
    count T (experiment T extIndex π) i w =
      countE (fun b : Bool => b = true) (fun j => decide (i = w.coin.1 j)) := by
  rw [count,count_range,← Fin.sum_univ_eq_sum_range]
  simp [countE, mark, experiment, extIndex]

theorem count_meas (i : ℕ) : Measurable (count T (experiment T extIndex π) i) := by
  apply of_sections
  intro e
  simp only [count_word]
  exact (measurable_of_countable (fun s : Fin T → ℕ ↦ countE (fun b : Bool => b = true)
    (fun j => decide (i = s j)))).comp measurable_fst

theorem probe_meas (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s))
    (i : ℕ) : Measurable (probe T (experiment T extIndex π) i) := by
  have ops : EventOps (fun p : Ω → Prop ↦ MeasurableSet {ω | p ω}) :=
    ⟨MeasurableSet.univ,MeasurableSet.empty,fun a b ↦ a.inter b,fun a b ↦ a.union b⟩
  apply of_sections
  intro e
  apply measurable_from_prod_countable_right
  intro s B _
  exact execute_preimage ops (π s) (hp s) (fun _ ↦ false) e (List.range T).length [] (List.range T)
    (fun obs ↦ (if hits (fun j ↦ decide (i = extIndex s j)) (probePositions obs) = 0
      then (0:ℝ) else 1) ∈ B)

theorem count_law (i : ℕ) (v : ℝ) :
    (joint T μ).real {w | count T (experiment T extIndex π) i w < v} =
      (Measure.pi (fun _ : Fin T => geom)).real {x |
        countE (fun b : Bool => b = true) (fun j => decide (i = x j)) < v} := by
  let A := {x : Fin T → ℕ | countE (fun b : Bool => b = true) (fun j => decide (i = x j)) < v}
  have hm : MeasurableSet (A ×ˢ (Set.univ : Set Ω)) := (Set.to_countable A).measurableSet.prod MeasurableSet.univ
  have m := mix_rect (noises (List.range T)) (ne _) (trialLaw μ geom T) (fun _ => true)
    (A ×ˢ Set.univ) hm
  have eq : {w | count T (experiment T extIndex π) i w < v} =
      {z : Space T Ω | true = true ∧ z.coin ∈ A ×ˢ Set.univ} := by
    ext w
    simp [count_word,A]
  have nz : ((noises (List.range T)).length : ℝ) ≠ 0 := by
    have h := List.length_pos_iff.mpr (ne (List.range T))
    positivity
  rw [eq,joint,m]
  simp [Sampling.total_const,nz,trialLaw,Measure.real,Measure.prod_prod,A]

end C12.Star
