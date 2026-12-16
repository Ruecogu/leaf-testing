import LeafTesting.Pointwise.PointUniform
open MeasureTheory Filter
noncomputable section
namespace C12.Elim
open Protocol Adaptive

private theorem excess_pos (T : Nat) (π : Policy) (r : Rule) :
    0 ≤ excess (List.range T) π r := by
  unfold excess
  apply div_nonneg _ (by positivity)
  apply sub_nonneg.mpr
  apply Nat.cast_le.mpr
  have h := adaptive_loss (List.range T) (fun _ ↦ 0) π r List.nodup_range
  omega

theorem point_general {X H : Type} [MeasurableSpace X] [Nonempty X] [Countable H]
    (predict : H → X → Bool) (hp : ∀ h, Measurable (predict h))
    (m : Nat → Nat) (hm : Tendsto m atTop atTop) :
    ∃ strategy : Nat → List X → Policy, ∀ h : H, ∀ᶠ T in atTop,
      let f := fun x : Fin T → X ↦ excess (List.range T)
        (strategy T ((List.range T).map (extendInput x))) (predict h ∘ extendInput x)
      (∀ x : Nat → X, excess (List.range T) (strategy T ((List.range T).map x))
        (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1)) ∧
      Measurable f ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        Integrable f (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
        v = ∫ x, f x ∂Measure.pi (fun _ : Fin T ↦ μ)} ≤ 2/3*((m T:ℝ)-1) := by
  cases isEmpty_or_nonempty H with
  | inl empty => exact ⟨fun _ _ ↦ policy [],fun h ↦ isEmptyElim h⟩
  | inr full =>
    obtain ⟨enum,onto⟩ := exists_surjective_nat H
    let read := fun (i : Nat) (l : List Bool) ↦ l[i]?.getD false
    obtain ⟨A,ha⟩ := point_upper read m hm
    let code := fun (T : Nat) (x : X) ↦ List.ofFn (fun i : Fin (m T) ↦ predict (enum i.val) x)
    let strategy := fun T (l : List X) ↦ A T (l.map (code T))
    refine ⟨strategy, ?_⟩
    intro h
    obtain ⟨i,rfl⟩ := onto h
    filter_upwards [ha i,hm.eventually (eventually_gt_atTop i)] with T hb hi
    intro f
    have eq (x : Nat → X) : predict (enum i) ∘ x = read i ∘ code T ∘ x := by
      funext p
      simp [read,code,hi]
    let c := 2/3*((m T:ℝ)-1)
    have bound (x : Nat → X) :
        excess (List.range T) (strategy T ((List.range T).map x)) (predict (enum i) ∘ x) ≤ c := by
      rw [eq x]
      unfold strategy
      rw [List.map_map]
      exact hb _
    let sig := fun (x : Fin T → X) (j : Fin T) (k : Fin (m T)) ↦ predict (enum k.val) (x j)
    have hs : Measurable sig := Measurable.of_eval (fun j ↦ Measurable.of_eval
      (fun k ↦ (hp (enum k.val)).comp (measurable_pi_apply j)))
    let decode := fun (s : Fin T → Fin (m T) → Bool) (p : Nat) ↦
      if h : p < T then List.ofFn (s ⟨p,h⟩) else code T (Classical.arbitrary X)
    let cost := fun s ↦ excess (List.range T) (A T ((List.range T).map (decode s))) (read i ∘ decode s)
    have fac : f = cost ∘ sig := by
      funext x
      have w : code T ∘ extendInput x = decode (sig x) := by
        funext p
        simp only [Function.comp_apply,extendInput,decode]
        split <;> rfl
      unfold f strategy
      rw [eq, List.map_map, w]
      rfl
    have meas : Measurable f := fac.symm ▸ (measurable_of_countable cost).comp hs
    have hi' (μ : Measure X) [IsProbabilityMeasure μ] :
        Integrable f (Measure.pi (fun _ : Fin T ↦ μ)) := by
      apply (integrable_const c).mono' meas.aestronglyMeasurable
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (excess_pos _ _ _)]
      exact bound _
    refine ⟨bound,meas,fun μ _ ↦ hi' μ,csSup_le ?_ ?_⟩
    · exact ⟨_,Measure.dirac (Classical.arbitrary X),inferInstance,rfl⟩
    · rintro v ⟨μ,hμ,rfl⟩
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono (hi' μ) (integrable_const c) (fun x ↦ bound (extendInput x))

end C12.Elim
