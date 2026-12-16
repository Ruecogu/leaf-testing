import LeafTesting.Pointwise.Few
import LeafTesting.Pointwise.SparseRate
import LeafTesting.Pointwise.PointUniform
import LeafTesting.LowerBound.ExcessInt
namespace C12.Elim
open Protocol MeasureTheory Filter C12.Matrix
open scoped Classical

theorem sparse_exclude {X H : Type} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] [Nonempty X] (predict : H → X → Bool) (m : Nat → Nat)
    (hm : Tendsto (fun T ↦ (m T : ℝ) / Real.log T) atTop (nhds 0))
    (cap : ∀ T (l : List X), l.length = T → ∀ h,
      (l.toFinset.filter (fun i ↦ predict h i = true)).card ≤ m T) :
    ∀ᶠ T : Nat in atTop, ∃ A : List X → Policy, ∀ h : H, ∀ μ : Measure X,
      IsProbabilityMeasure μ →
      let f := fun x : Fin T → X ↦ excess (List.range T)
        (A ((List.range T).map (extendInput x))) (predict h ∘ extendInput x)
      Integrable f (Measure.pi (fun _ : Fin T ↦ μ)) ∧
      (∫ x, f x ∂Measure.pi (fun _ : Fin T ↦ μ)) <
        (127:ℝ)/16384 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) := by
  have l : Tendsto (fun T : Nat ↦ Real.log (T:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have rate := sparse_rate (fun T ↦ m T + 1) (by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero,Pi.inv_apply] using
      hm.add l.inv_tendsto_atTop)
  filter_upwards [eventually_gt_atTop (0:Nat),rate] with T ht small
  let K := min (m T+1) T
  have kp : 1 ≤ K := by unfold K; omega
  have ku : K ≤ (List.range T).length := by rw [List.length_range]; exact min_le_right _ _
  let read := fun (l : List X) (j : Nat) ↦ l[j]?.getD (Classical.arbitrary X)
  let A := fun l ↦ Classical.choose (prop_few (List.range T) List.nodup_range (read l) K kp ku)
  refine ⟨A,?_⟩
  intro h μ prob f
  let B := (5:ℝ)/3 * Real.sqrt ((K:ℝ)*T)
  have ub (x : Fin T → X) : f x ≤ B := by
    let xs := (List.range T).map (extendInput x)
    have eq : read xs = extendInput x := by
      funext j
      by_cases hj : j < T
      · simp [read,xs,hj]
      · simp [read,xs,extendInput,hj]
    have card : (xs.toFinset.filter (fun i ↦ predict h i = true)).card ≤ K := by
      have len : xs.length = T := by simp [xs]
      exact le_min ((cap T xs len h).trans (Nat.le_succ _))
        ((Finset.card_filter_le _ _).trans ((List.toFinset_card_le xs).trans len.le))
    have q := Classical.choose_spec
      (prop_few (List.range T) List.nodup_range (read xs) K kp ku) (predict h)
    change _ → excess _ (A xs) _ ≤ _ at q
    have a := q (by rw [eq]; exact card)
    change excess _ (A xs) (predict h ∘ read xs) ≤ _ at a
    rw [eq,List.length_range] at a
    exact a
  have hi : Integrable f (Measure.pi (fun _ : Fin T ↦ μ)) := by
    apply (integrable_const B).mono' (measurable_of_countable f).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Star.excess_bounds _ _ _).1]
    exact ub x
  refine ⟨hi,lt_of_le_of_lt ?_ small⟩
  have avg := integral_mono hi (integrable_const B) ub
  rw [integral_const,probReal_univ,one_smul] at avg
  exact avg.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity))) (by positivity))

end C12.Elim
