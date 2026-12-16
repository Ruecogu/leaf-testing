import LeafTesting.Pointwise.StarIntegrated

namespace C12.Star
open Protocol Adaptive Elim MeasureTheory

variable {Ω S : Type}

/-- The horizon is used by probe and charge, while the data are full sequences. -/
def experiment (_T : Nat) (x : S → Nat → Nat) (π : S → Ω → Policy) :
    Run (Matrix.Trial Env (S × Ω)) where
  input w := x w.coin.1
  rule w := π w.coin.1 w.coin.2
  noise w := w.sample

variable [MeasurableSpace Ω] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private theorem history_meas (T : Nat) (π : S → Ω → Policy)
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

private theorem cost_length (r : Rule) (obs : History) :
    Adaptive.cost r obs ≤ 2 * (processed obs).length := by
  unfold Adaptive.cost
  induction obs with
  | nil => exact Nat.le_refl _
  | cons o obs ih =>
    cases o with
    | skip p | probe p _ =>
      cases hr : r p <;> simp [processed,Counts.bCount,Counts.cCount,hr] <;> omega

private theorem charge_int (T : Nat) (x : S → Nat → Nat) (π : S → Ω → Policy)
    (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s))
    (P : Measure (Matrix.Trial Env (S × Ω))) [IsProbabilityMeasure P] (r : S → Rule) :
    Integrable (charge T (experiment T x π) (fun w ↦ r w.coin.1)) P := by
  have m := history_meas T π hp r (fun s h ↦ (Adaptive.cost (r s) h : ℝ)/2)
  apply (integrable_const (μ := P) (T:ℝ)).mono' m.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  let xs := List.range T
  let pol := π w.coin.1 w.coin.2
  let row := r w.coin.1
  let obs := play xs pol row w.sample
  have eq : (processed obs).length = T :=
    (execute_processes_all pol row w.sample xs.length [] xs (Nat.le_refl _)).length_eq.trans
      List.length_range
  have h := cost_length row obs
  rw [eq] at h
  change ‖(Adaptive.cost row obs : ℝ)/2‖ ≤ (T:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have a := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at a
  linarith only [a]

theorem experiment_integrable (T : Nat) (x : S → Nat → Nat) (π : S → Ω → Policy)
    (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s))
    (P : Measure (Matrix.Trial Env (S × Ω))) [IsProbabilityMeasure P] :
    let a := experiment T x π
    (∀ i, Integrable (probe T a i) P) ∧ (∀ i, Integrable (charge T a (mark a i)) P) ∧
      Integrable (charge T a zero) P := by
  refine ⟨?_,fun i ↦ charge_int T x π hp P (fun s j ↦ decide (i = x s j)),
    charge_int T x π hp P (fun _ _ ↦ false)⟩
  intro i
  have m := history_meas T π hp (fun _ _ ↦ false) (fun s obs ↦
    if hits (fun j ↦ decide (i = x s j)) (probePositions obs) = 0 then 0 else 1)
  apply (integrable_const (μ := P) (1:ℝ)).mono' m.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  split <;> simp

end C12.Star
