import LeafTesting.Pointwise.ChargeIntegral
namespace C12.Star
open Protocol Elim MeasureTheory Adaptive Sampling

theorem excess_bounds (T : Nat) (π : Policy) (r : Rule) :
    0 ≤ excess (List.range T) π r ∧ excess (List.range T) π r ≤ T := by
  let xs := List.range T
  let a : Env := fun _ ↦ 0
  have u := Adaptive.mono xs a (fun e ↦ Trace.learner r e (play xs π r e))
    (fun _ ↦ T) (fun e ↦ (learner_le_fuel π r e xs.length [] xs).trans_eq List.length_range)
  rw [productSum_constant,Nat.mul_comm] at u
  have h := adaptive_loss xs a π r List.nodup_range
  have b : productSum xs a (fun e ↦ Trace.comparator r e xs) ≤
      productSum xs a (fun e ↦ Trace.learner r e (play xs π r e)) := by omega
  unfold excess
  refine ⟨div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr b)) (by positivity), ?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 4^xs.length)).mpr
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast u)

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

theorem excess_int (T : Nat) (π : S → Ω → Policy)
    (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s))
    (μ : Measure (S × Ω)) [IsProbabilityMeasure μ] (r : S → Rule) :
    Integrable (fun w ↦ excess (List.range T) (π w.1 w.2) (r w.1)) μ := by
  let xs := List.range T
  have ops : EventOps (fun p : Ω → Prop ↦ MeasurableSet {ω | p ω}) :=
    ⟨MeasurableSet.univ,MeasurableSet.empty,fun a b ↦ a.inter b,fun a b ↦ a.union b⟩
  have hm : Measurable (fun w : S × Ω ↦ excess xs (π w.1 w.2) (r w.1)) := by
    apply measurable_from_prod_countable_right
    intro s
    have aux (l : List Nat) (a : Env) : Measurable (fun ω ↦
        (productSum l a (fun e ↦ Trace.learner (r s) e (play xs (π s ω) (r s) e)) : ℝ)) := by
      induction l generalizing a with
      | nil =>
        intro B _
        exact learner_preimage ops (π s) (hp s) (r s) a xs.length [] xs (fun n ↦ (n:ℝ) ∈ B)
      | cons j l ih =>
        simp only [productSum,sumFour,Nat.cast_add]
        exact (((ih _).add (ih _)).add (ih _)).add (ih _)
    unfold excess
    apply Measurable.div_const
    exact (aux xs (fun _ ↦ 0)).sub (measurable_const (a :=
      (productSum xs (fun _ ↦ 0) (fun e ↦ Trace.comparator (r s) e xs) : ℝ)))
  apply (integrable_const (μ := μ) (T:ℝ)).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  have h := excess_bounds T (π w.1 w.2) (r w.1)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

end C12.Star
