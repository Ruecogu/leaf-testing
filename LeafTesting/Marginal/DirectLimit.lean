import LeafTesting.Marginal.DirectReplay
namespace C12.Matrix.Ber
open Panels MeasureTheory Marginal OrderPolicy Empirical Filter
variable {T d : ℕ} (G : (Fin T → X) → Draw)

theorem direct_fiber (ok : ∀ s, Fits d s (G s)) (s : Fin T → X) (h : H) :
    let r := predict h ∘ Elim.extendInput s
    let f := fun z ↦ Elim.excess (List.range T) (act T (direct G) s z) r
    Integrable f Shared.coin ∧ (∫ z, f z ∂Shared.coin) ≤ envelope d T s := by
  intro r f
  let x := Elim.extendInput s
  let xs := (List.range T).map x
  let π := fun i : (G s).A ↦ toPool (policyOf (fun _ ↦ (G s).tree i)) xs
  have ex : (fun j : Fin T ↦ x j) = s := by funext i; simp [x,Elim.extendInput]
  have ed : decode T xs = s := (decode_eq x).trans ex
  have ea (z : ℝ) : act T (direct G) s z = π (pick G s z) := by
    funext hist rem ne
    cases rem with
    | nil => exact False.elim (ne rfl)
    | cons j js =>
      change toPool (policyOf (fun l ↦ (G (decode T l)).tree (pick G (decode T l) z)))
        xs hist (j::js) ne = _
      simp only [toPool,policyOf,π]
      rw [ed]
  let b := fun i ↦ Elim.excess (List.range T) (π i) r
  have ef : f = fun z ↦ b (pick G s z) := by funext z; unfold f; rw [ea]
  rw [ef]
  obtain ⟨hi,e⟩ := (Classical.choose_spec (Shared.simulate (G s).law)).2 b
  refine ⟨hi,e.trans_le ?_⟩
  apply seed_noise
  intro y
  let v := fun i : Fin T ↦ y i
  have loss (i : (G s).A) : (fixedLoss (List.range T) (π i) y : ℝ) =
      Panels.cost (List.ofFn v) (play ((G s).tree i) (List.ofFn v)) := by
    unfold π xs
    rw [plan_score,range_map T y]
    · rw [List.length_range]; exact (ok s).1 _
  simp only [loss]
  have eq := game_cost T x y h
  rw [ex] at eq
  have bound := (ok s).2 v h
  rw [show err h (Panels.labels s v) = _ from eq] at bound
  exact sub_le_iff_le_add'.mp (bound.trans (paper_le d T s))

theorem direct_mean (ok : ∀ s, Fits d s (G s)) (ν : Measure X) [IsProbabilityMeasure ν]
    (ht : 0 < T) (h : H) :
    D T ν Shared.coin (direct G) h ≤ ∫ s, envelope d T s ∂Measure.pi (fun _ : Fin T ↦ ν) := by
  let μ := Measure.pi (fun _ : Fin T ↦ ν)
  let f := fun w : (Fin T → X) × ℝ ↦ Elim.excess (List.range T) (act T (direct G) w.1 w.2)
    (predict h ∘ Elim.extendInput w.1)
  have nn (w) : 0 ≤ f w := (Star.excess_bounds _ _ _).1
  have joint : Integrable f (μ.prod Shared.coin) :=
    Star.excess_int T (act T (direct G)) (fun _ ↦ direct_legal G _) _
      (fun s ↦ predict h ∘ Elim.extendInput s)
  have env := (envelope_mean ν d T ht).1
  have en (s : Fin T → X) : 0 ≤ envelope d T s :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change (∫ w, f w ∂μ.prod Shared.coin) ≤ ∫ s, envelope d T s ∂μ
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg en)).mp
  rw [ofReal_integral_eq_lintegral_ofReal joint (Eventually.of_forall nn),
    ofReal_integral_eq_lintegral_ofReal env (Eventually.of_forall en),
    lintegral_prod _ (joint.aemeasurable.ennreal_ofReal)]
  apply lintegral_mono
  intro s
  dsimp only
  have q := direct_fiber G ok s h
  rw [← ofReal_integral_eq_lintegral_ofReal q.1 (Eventually.of_forall (fun z ↦ nn (s,z)))]
  exact ENNReal.ofReal_le_ofReal q.2

theorem direct_limit (G : ∀ T : ℕ, (Fin T → X) → Draw)
    (ok : ∀ T s, Fits d s (G T s)) (ν : Measure X) [IsProbabilityMeasure ν] :
    Tendsto (fun T ↦ worst (D T ν Shared.coin (direct (G T))) / scale T) atTop (nhds 0) ∧
    Tendsto (fun T ↦ V T ν / scale T) atTop (nhds 0) :=
  panel_limit ν d _ (fun T _ ↦ ⟨ℝ,inferInstance,Shared.coin,Shared.prob,
    direct (G T),direct_legal _,rfl⟩) (fun T ht ↦ direct_mean _ (ok T) ν ht)

end C12.Matrix.Ber
