import LeafTesting.Marginal.ExpGoodPool
import LeafTesting.Marginal.ExpRows

namespace C12.Matrix.Ber
open Params MeasureTheory Marginal Original

/-- Select the row after integrating the entire joint experiment. -/
theorem select_good {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l : List ℕ) (ne : l ≠ []) (f : ℕ → Ω → ℝ) (h : ∀ i, Integrable (f i) μ)
    (E : Set Ω) (me : MeasurableSet E) (a : ℝ) (ha : 0 ≤ a)
    (nn : ∀ i w, 0 ≤ f i w)
    (lower : ∀ w ∈ E, l.length * a ≤ rs l (fun i ↦ f i w)) :
    ∃ i ∈ l, μ.real E * a ≤ ∫ w, f i w ∂μ := by
  let b := μ.real E * a
  have u := rs_integral μ l f h
  have sm (w) : 0 ≤ rs l (fun i ↦ f i w) := by
    unfold rs
    exact List.sum_nonneg (by intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact nn i w)
  have v : (l.length:ℝ) * b ≤ rs l (fun i ↦ ∫ w, f i w ∂μ) := by
    rw [← u.2]
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg sm)).mp
    rw [ofReal_integral_eq_lintegral_ofReal u.1 (Filter.Eventually.of_forall sm)]
    have z := lintegral_mono (μ := μ) (f := E.indicator (fun _ ↦ ENNReal.ofReal (l.length * a)))
      (g := fun w ↦ ENNReal.ofReal (rs l (fun i ↦ f i w))) (by
        intro w
        by_cases hw : w ∈ E
        · rw [Set.indicator_of_mem hw]; exact ENNReal.ofReal_le_ofReal (lower w hw)
        · rw [Set.indicator_of_notMem hw]; exact bot_le)
    rw [lintegral_indicator me,lintegral_const,Measure.restrict_apply_univ] at z
    rwa [show (l.length:ℝ)*b = l.length*a*μ.real E by unfold b; ring,
      ENNReal.ofReal_mul (by positivity),Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_contra! bad
  suffices ∀ s : List ℕ, s ≠ [] → (∀ i ∈ s, (∫ ω, f i ω ∂μ) < b) →
      rs s (fun i ↦ ∫ ω, f i ω ∂μ) < s.length * b from (not_lt_of_ge v) (this l ne bad)
  intro s
  induction s with
  | nil => simp
  | cons i l ih =>
    intro _ hs
    have a := hs i (by simp)
    have w : rs l (fun i ↦ ∫ ω, f i ω ∂μ) ≤ l.length * b := by
      by_cases e : l = []
      · simp [e,rs]
      exact (ih e (fun j hj ↦ hs j (List.mem_cons_of_mem i hj))).le
    simp only [rs,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at w ⊢
    linarith

theorem good_rate {N k n : ℕ} (p : Ready N k n) :
    probParam N*N = block N/16 ∧ probParam N*N/4 ≤ (margin n:ℝ)/2 := by
  unfold probParam block
  rw [real_k p]
  let t := Real.sqrt ((k:ℝ)/N)/16
  have sq : (t*N)^2 = N*(k:ℝ)/256 := (fixed_balance p).2.2
  constructor
  · apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity) <;>
      rw [div_pow,Real.sq_sqrt (by positivity)] <;> unfold t at sq <;> linarith
  · have a : (N:ℝ)*k < 256*((n:ℝ)+1)^2 := by exact_mod_cast p.fu
    have u : t*N ≤ n+1 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith
    have c := (Nat.cast_le (α := ℝ)).mpr (show n+1 ≤ 2*margin n by unfold margin; omega)
    push_cast at c
    unfold t at u
    linarith
end C12.Matrix.Ber
