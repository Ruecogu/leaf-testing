import LeafTesting.Protocol.DPolicySignal

namespace C12.Elim
open MeasureTheory Filter Protocol
variable {X H : Type} [MeasurableSpace X] [Nonempty X] [Countable H]

theorem point_signal (predict : H → X → Bool) (hp : ∀ h, Measurable (predict h))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    ∃ A : ℕ → List X → Policy, (∀ T, finiteSignal T (A T)) ∧
      ∀ h : H, ∀ᶠ T in atTop, ∀ x : ℕ → X, excess (List.range T)
        (A T ((List.range T).map x)) (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1) := by
  cases isEmpty_or_nonempty H with
  | inl empty =>
    exact ⟨fun _ _ ↦ policy [], fun _ ↦ ⟨0,fun _ _ _ ↦ false, fun _ ↦ policy [],
      measurable_const,fun _ ↦ rfl⟩, fun h ↦ isEmptyElim h⟩
  | inr full =>
    obtain ⟨enum,onto⟩ := exists_surjective_nat H
    let read := fun (i : ℕ) (l : List Bool) ↦ l[i]?.getD false
    obtain ⟨A,ha⟩ := point_upper read m hm
    let code := fun (T : ℕ) (x : X) ↦ List.ofFn (fun i : Fin (m T) ↦ predict (enum i.val) x)
    refine ⟨fun T l ↦ A T (l.map (code T)),?_,?_⟩
    · intro T
      let σ := fun (x : Fin T → X) (j : Fin T) (k : Fin (m T)) ↦ predict (enum k.val) (x j)
      have hs : Measurable σ := Measurable.of_eval (fun j ↦ Measurable.of_eval
        (fun k ↦ (hp (enum k.val)).comp (measurable_pi_apply j)))
      let decode := fun (s : Fin T → Fin (m T) → Bool) (p : ℕ) ↦
        if h : p < T then List.ofFn (s ⟨p,h⟩) else code T (Classical.arbitrary X)
      refine ⟨m T,σ,fun s ↦ A T ((List.range T).map (decode s)),hs,?_⟩
      intro x
      have w : code T ∘ extendInput x = decode (σ x) := by
        funext p
        simp only [Function.comp_apply,extendInput,decode]
        split <;> rfl
      simp only [publicInput,List.map_map,w]
    · intro h
      obtain ⟨i,rfl⟩ := onto h
      filter_upwards [ha i,hm.eventually (eventually_gt_atTop i)] with T hb hi
      intro x
      have eq : predict (enum i) ∘ x = read i ∘ code T ∘ x := by
        funext p
        simp [read,code,hi]
      rw [eq,List.map_map]
      exact hb _

/-- Appendix upper bound with all decision fibers and all risks measurable,
including horizons before the comparator is represented. -/
theorem point_legal (predict : H → X → Bool) (hp : ∀ h, Measurable (predict h))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    ∃ A : ℕ → List X → Policy, (∀ T, stepLegal T (A T)) ∧
      (∀ T h, Measurable (conditional T (A T) (predict h)) ∧
        ∀ μ : Measure X, IsProbabilityMeasure μ → Integrable (conditional T (A T) (predict h))
          (Measure.pi (fun _ : Fin T ↦ μ))) ∧
      ∀ h : H, ∀ᶠ T in atTop,
        (∀ x : ℕ → X, excess (List.range T)
          (A T ((List.range T).map x)) (predict h ∘ x) ≤ 2/3*((m T:ℝ)-1)) ∧
        sSup {v : ℝ | ∃ μ : Measure X, IsProbabilityMeasure μ ∧
          v = iidD T (A T) μ (predict h)} ≤ 2/3*((m T:ℝ)-1) := by
  obtain ⟨A,ha,b⟩ := point_signal predict hp m hm
  refine ⟨A,fun T ↦ (ha T).legal,fun T h ↦ (ha T).cost _ (hp h),?_⟩
  intro h
  filter_upwards [b h] with T bound
  refine ⟨bound,csSup_le ?_ ?_⟩
  · exact ⟨_,Measure.dirac (Classical.arbitrary X),inferInstance,rfl⟩
  · rintro v ⟨μ,hμ,rfl⟩
    have hi := ((ha T).cost _ (hp h)).2 μ hμ
    simpa only [iidD,integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const (2/3*((m T:ℝ)-1)))
        (fun x ↦ bound (extendInput x))

end C12.Elim
