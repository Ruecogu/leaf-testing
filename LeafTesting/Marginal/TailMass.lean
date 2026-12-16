import LeafTesting.Marginal.MarginalValue
namespace C12.Marginal
open C12.Matrix MeasureTheory Filter
noncomputable section

private def enumX : ℕ → X := Classical.choose (exists_surjective_nat X)

def exhaustion (k : ℕ) : Finset X := (Finset.range k).image enumX

theorem exhaustion_card (k : ℕ) : (exhaustion k).card ≤ k :=
  Finset.card_image_le.trans_eq (Finset.card_range k)

theorem exhaustion_mono : Monotone exhaustion :=
  fun _ _ h => Finset.image_mono enumX (Finset.range_mono h)

theorem exhaustion_covers (x : X) : ∃ k, x ∈ exhaustion k := by
  obtain ⟨j,hj⟩ := Classical.choose_spec (exists_surjective_nat X) x
  exact ⟨j+1,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_self _),hj⟩⟩

theorem tail_mass (ν : Measure X) [IsProbabilityMeasure ν] :
    Tendsto (fun k ↦ ν.real ((exhaustion k : Set X)ᶜ)) atTop (nhds 0) := by
  let A := fun k ↦ (exhaustion k : Set X)ᶜ
  have anti : Antitone A := fun _ _ h ↦ Set.compl_subset_compl.mpr (exhaustion_mono h)
  have cap : ⋂ k, A k = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨k,hk⟩ := exhaustion_covers x
    exact Set.mem_iInter.mp hx k hk
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun k ↦ (show MeasurableSet (A k) from trivial).nullMeasurableSet)
    anti ⟨0,measure_ne_top _ _⟩
  rw [cap,measure_empty] at lim
  simpa [Measure.real, A, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

theorem finite_tail (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset X, ν.real ((F : Set X)ᶜ) < ε := by
  obtain ⟨k,hk⟩ := ((tail_mass ν).eventually (gt_mem_nhds he)).exists
  exact ⟨exhaustion k,hk⟩

end
end C12.Marginal
