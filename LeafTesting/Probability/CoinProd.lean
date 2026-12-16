import LeafTesting.Marginal.Dual
namespace C12.Dual
open MeasureTheory C12.Matrix

theorem coin_meas {S : Type} [MeasurableSpace S] :
    Measurable (fun z : Trial (List Nat) S =>
      (z.coin, (⟨z.sample,()⟩ : Trial (List Nat) Unit))) := by
  apply of_sections
  intro s
  exact measurable_id.prodMk (show Measurable (fun _ : S => (⟨s,()⟩ : Trial (List Nat) Unit)) from measurable_const)

theorem coin_prod {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (l : List (List Nat)) (ne : l ≠ []) :
    P.prod (mix l (Measure.dirac ())) =
      (mix l P).map (fun z => (z.coin, (⟨z.sample,()⟩ : Trial (List Nat) Unit))) := by
  classical
  have h₁ := mix_prob l ne (Measure.dirac ())
  have h₂ := mix_prob l ne P
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply coin_meas (hs.prod ht)]
  let B := fun x : List Nat => decide ((⟨x,()⟩ : Trial (List Nat) Unit) ∈ t)
  have a := mix_rect l ne P B s hs
  have b := mix_rect l ne (Measure.dirac ()) B Set.univ MeasurableSet.univ
  have et : {z : Trial (List Nat) Unit | B z.sample = true ∧ z.coin ∈ Set.univ} = t := by
    ext ⟨x,⟨⟩⟩
    simp [B]
  rw [et,probReal_univ,mul_one] at b
  have er : (fun z : Trial (List Nat) S => (z.coin, (⟨z.sample,()⟩ : Trial (List Nat) Unit))) ⁻¹'
      (s ×ˢ t) = {z | B z.sample = true ∧ z.coin ∈ s} := by
    ext z
    simp [B,and_comm]
  rw [er]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  change (mix l P).real _ = P.real s * (mix l (Measure.dirac ())).real t
  rw [a,b,mul_comm]

end C12.Dual
