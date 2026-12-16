import LeafTesting.Probability.DConditional
import LeafTesting.Dimension.DClass
namespace C12.Matrix.Ber
open MeasureTheory Filter Marginal Original Dim
noncomputable section

/-- B55. Fix both the row and the column set before the entire table draw. -/
theorem table_mean {M D : ℕ} (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1)
    (i : Fin M) (s : Finset (Fin D)) :
    (Original.iid (Original.iid (coin p lo hi) D) M).avg
      (fun a => ((s.filter fun j => a i j = true).card:ℝ)) = s.card*p := by
  let P := Original.iid (coin p lo hi) D
  let g := fun x : Fin D → Bool => ((s.filter fun j => x j = true).card:ℝ)
  let f := fun j x => if j = i then g x else 1
  have m (j : Fin M) : P.avg (f j) = if j = i then s.card*p else 1 := by
    by_cases h : j = i
    · simpa [f,h,P,g] using fixed_mean p lo hi D s
    · simp [f,h,Original.Law.avg,P.norm]
  have a := iid_factor P M f
  simp only [m] at a
  simpa [f,g,P] using a

theorem zero_linear : ∃ h : H, (∀ x, predict h x = false) ∧
    ∀ (T : ℕ) (x : ℕ → X), Elim.noiseMean (List.range T)
      (fun e => Trace.comparator (predict h ∘ x) e (List.range T)) = (T:ℝ)/4 := by
  obtain ⟨h,_,_,hz,_⟩ := hindsight_gap start le_rfl
  refine ⟨h,hz,?_⟩
  intro T x
  have e : predict h ∘ x = fun _ => false := funext fun i => hz (x i)
  rw [e]
  simpa only [List.length_range] using Elim.zero_comparator (List.range T) List.nodup_range

def pureBadRate (T : ℕ) :=
  if ht : start ≤ T then
    (Measure.pi (fun _ : Fin T => muT T ht)).real (collision T T ∪ lowRows ht T)
  else 0

theorem pure_bad_limit : Tendsto pureBadRate atTop (nhds 0) := by
  have h : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a : Tendsto (fun T : ℕ => 1/(2*(T:ℝ))+1/(T:ℝ)) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (h.const_mul_atTop (show (0:ℝ)<2 by norm_num))).add
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a ?_ ?_
  · filter_upwards [eventually_ge_atTop start] with T ht
    rw [pureBadRate,dite_eq_left ht]
    exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop start] with T ht
    rw [pureBadRate,dite_eq_left ht]
    exact (pure_bad T ht).1.trans (pure_bad T ht).2
end
end C12.Matrix.Ber
