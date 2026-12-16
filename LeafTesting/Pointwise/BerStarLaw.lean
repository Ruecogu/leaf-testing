import LeafTesting.Pointwise.BerPoint
import LeafTesting.Marginal.BerValue
namespace C12.Matrix.Ber
open Protocol Adaptive C12.Star MeasureTheory Marginal Filter

/-- Only entries in the remaining list affect future loss, even after a skip. -/
theorem learner_local (π : Policy) (r s : ℕ → Bool) (e : Env) (fuel : ℕ)
    (h : History) (l : List ℕ) (eq : ∀ j ∈ l, r j = s j) :
    Trace.learner r e (execute π r e fuel h l) =
      Trace.learner s e (execute π s e fuel h l) := by
  induction fuel generalizing h l with
  | zero => rfl
  | succ n ih =>
    by_cases he : l = []
    · subst l; rfl
    have hp := eq _ (π h l he).1.property
    have recEq (g : History) := ih g (l.erase (π h l he).1.val)
      (fun j hj => eq j (List.mem_of_mem_erase hj))
    simp only [execute, he, ↓reduceDIte, hp]
    split <;> simp only [Trace.learner,hp,recEq]

theorem excess_local (π : Policy) (r s : ℕ → Bool) (l : List ℕ)
    (eq : ∀ j ∈ l, r j = s j) : Elim.excess l π r = Elim.excess l π s := by
  have a : (fun e => Trace.learner r e (play l π r e)) =
      (fun e => Trace.learner s e (play l π s e)) :=
    funext fun e => learner_local π r s e _ _ _ eq
  have b : (fun e => Trace.comparator r e l) = (fun e => Trace.comparator s e l) := by
    funext e
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    simp only [eq j hj]
  unfold Elim.excess
  rw [a,b]

theorem star_iid (x : ℕ → X) (T : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (trialLaw μ geom T).map (Prod.map (fun s : Fin T → ℕ => x ∘ s) (@id Ω)) =
    (Measure.pi (fun _ : Fin T => geom.map x)).prod μ := by
  have hx := measurable_of_countable x
  have hm : Measurable (fun s : Fin T → ℕ => x ∘ s) :=
    measurable_of_countable _
  unfold trialLaw
  rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  exact congrArg (fun ν => ν.prod μ)
    (Measure.pi_map_pi (μ := fun _ : Fin T => geom) (f := fun _ => x)
      (fun _ => hx.aemeasurable))

theorem risk_eq_D (x : ℕ → X) (T : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Learner Ω) (ha : Admissible A)
    (h : H) : risk x T μ A h = D T (geom.map x) μ A h := by
  have hm : Measurable (fun s : Fin T → ℕ => x ∘ s) :=
    measurable_of_countable _
  have : IsProbabilityMeasure (geom.map x) :=
    ⟨by rw [Measure.map_apply (measurable_of_countable x) MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  have i := excess_int T (act T A) (fun s => ha _)
    ((Measure.pi (fun _ : Fin T => geom.map x)).prod μ) (fun s => predict h ∘ Elim.extendInput s)
  unfold D risk
  rw [← star_iid x T μ] at i ⊢
  rw [integral_map (hm.prodMap measurable_id).aemeasurable i.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with w
  have e : ∀ j ∈ List.range T, (x ∘ extIndex w.1) j = Elim.extendInput (x ∘ w.1) j := by
    intro j hj
    simp [extIndex,Elim.extendInput,List.mem_range.mp hj]
  change Elim.excess _ (onStar x T A w.1 w.2) _ =
    Elim.excess _ (act T A (x ∘ w.1) w.2) (predict h ∘ Elim.extendInput (x ∘ w.1))
  unfold onStar act
  rw [List.map_congr_left e]
  exact excess_local _ _ _ _ (fun j hj => congrArg (predict h) (e j hj))

/-- The fixed input law precedes the private spaces and the whole learner family. -/
theorem point_iid :
    ∃ (ν : Measure X) (o : H), IsProbabilityMeasure ν ∧ (∀ y, predict o y = false) ∧
      ∀ (Ω : ℕ → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => D T ν (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => D T ν (μ T) (A T) o) atTop atTop := by
  obtain ⟨x,o,_,neg,pr,q⟩ := point_lower
  refine ⟨geom.map x,o,pr,neg,?_⟩
  intro Ω ms μ prob A legal sub
  have e (T : ℕ) (h : H) := risk_eq_D x T (μ T) (A T) (legal T) h
  simpa only [e] using q Ω μ A legal (by simpa only [e] using sub)

end C12.Matrix.Ber
