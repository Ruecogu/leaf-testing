import LeafTesting.Probability.WordLaw
namespace C12.Original
open MeasureTheory
variable {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (T : ℕ) (b : X → Bool)

theorem measure_tail (d : ℝ) (hd : 0 ≤ d) :
    let p := ν.real {x | b x = true}
    (Measure.pi (fun _ : Fin T => ν)).real
      {x | countE (fun a : Bool => a = true) (fun i => b (x i)) < (1-d)*p*T} ≤
      Real.exp (-p*T*d^2/2) := by
  intro p
  have lo : 0 ≤ p := measureReal_nonneg
  have hi : p ≤ 1 := by
    simpa only [probReal_univ] using (measureReal_mono (μ := ν) (Set.subset_univ {x | b x = true}))
  let E := fun a : Bool ↦ a = true
  have he : (coin p lo hi).Pr E = p := by simp [Law.Pr,Law.avg,coin,E]
  rw [word_law ν T b p lo hi rfl (fun x ↦ countE E x < (1-d)*p*T)]
  simpa only [he] using lower_tail (coin p lo hi) T E d hd

theorem row_low (m : ℝ) (h : 3*m ≤ 4*T*ν.real {x | b x = true}) :
    (Measure.pi (fun _ : Fin T => ν)).real
      {x | countE (fun a : Bool => a = true) (fun i => b (x i)) < m/2} ≤
      Real.exp (-m/24) := by
  refine le_trans ?_ ((measure_tail ν T b (1/3) (by norm_num)).trans ?_)
  · refine measureReal_mono ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact lt_of_lt_of_le hx (by linarith only [h])
  · apply Real.exp_le_exp.mpr
    linarith only [h]

end C12.Original
