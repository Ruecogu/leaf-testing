import LeafTesting.Pointwise.StarMeas
import LeafTesting.Probing.ProbeModel

namespace C12.Star
open Protocol Adaptive Elim MeasureTheory Sampling
variable {Ω S : Type}
variable [MeasurableSpace Ω] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private theorem joint_meas (T : Nat) (π : S → Ω → Policy)
    (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s))
    (r : S → Rule) (f : S → History → ℝ) :
    Measurable (fun w : Matrix.Trial Env (S × Ω) ↦
      f w.coin.1 (play (List.range T) (π w.coin.1 w.coin.2) (r w.coin.1) w.sample)) := by
  have ops : EventOps (fun p : Ω → Prop ↦ MeasurableSet {ω | p ω}) :=
    ⟨MeasurableSet.univ,MeasurableSet.empty,fun a b ↦ a.inter b,fun a b ↦ a.union b⟩
  apply Matrix.of_sections
  intro e
  apply measurable_from_prod_countable_right
  intro s B _
  exact execute_preimage ops (π s) (hp s) (r s) e (List.range T).length [] (List.range T)
    (fun obs ↦ f s obs ∈ B)

private theorem cost_cap (r : Rule) (obs : History) :
    Adaptive.cost r obs ≤ 2 * (processed obs).length := by
  unfold Adaptive.cost
  induction obs with
  | nil => exact Nat.le_refl _
  | cons o obs ih =>
    cases o with
    | skip p | probe p _ =>
      cases hr : r p <;> simp [processed,Counts.bCount,Counts.cCount,hr] <;> omega


private theorem mean_charge (xs : List Nat) (nd : xs.Nodup) (π : Policy) (r : Rule) :
    Matrix.rs (Probe.noises xs) (fun e ↦ (Adaptive.cost r (play xs π r e) : ℝ)/2) /
      ((Probe.noises xs).length : ℝ) = Elim.excess xs π r := by
  have d := Matrix.rs_diff (Probe.noises xs) (fun e ↦ Adaptive.cost r (play xs π r e))
    (fun _ ↦ 0) 2
  simp only [Nat.cast_zero,sub_zero,total_const,Nat.mul_zero] at d
  rw [d, Probe.noises, noise_total, noise_length, Nat.cast_pow, Nat.cast_ofNat]
  unfold Elim.excess
  congr 1
  have h := congrArg (Nat.cast : ℕ → ℝ) (adaptive_loss xs (fun _ ↦ 0) π r nd)
  push_cast at h
  linarith only [h]

theorem charge_integral (T : Nat) (x : S → Nat → Nat) (π : S → Ω → Policy)
    (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s))
    (μ : Measure (S × Ω)) [IsProbabilityMeasure μ] (r : S → Rule) :
    (∫ w, charge T (experiment T x π) (fun w ↦ r w.coin.1) w
      ∂Matrix.mix (Probe.noises (List.range T)) μ) =
    ∫ w, Elim.excess (List.range T) (π w.1 w.2) (r w.1) ∂μ := by
  let xs := List.range T
  let f := charge T (experiment T x π) (fun w ↦ r w.coin.1)
  have hm : Measurable f := joint_meas T π hp r (fun s h ↦ (Adaptive.cost (r s) h : ℝ)/2)
  have hi (e : Env) : Integrable (fun w ↦ f ⟨e,w⟩) μ := by
    apply (integrable_const (μ := μ) (T:ℝ)).mono' (hm.comp (Matrix.section_meas e)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro w
    let obs := play xs (π w.1 w.2) (r w.1) e
    have eq : (processed obs).length = T :=
      (execute_processes_all (π w.1 w.2) (r w.1) e xs.length [] xs (Nat.le_refl _)).length_eq.trans
        List.length_range
    have h := cost_cap (r w.1) obs
    rw [eq] at h
    change ‖(Adaptive.cost (r w.1) obs : ℝ)/2‖ ≤ (T:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have a := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at a
    linarith only [a]
  refine (Matrix.mix_integral (Probe.noises xs) (Probe.ne xs) μ f hm hi).2.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w ↦ mean_charge xs List.nodup_range (π w.1 w.2) (r w.1)

end C12.Star
