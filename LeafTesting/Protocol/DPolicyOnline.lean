import LeafTesting.UpperBound.OnlineRisk
import LeafTesting.UpperBound.PositivePrior

namespace C12.Shared
open MeasureTheory Experts Protocol OrderPolicy Upper Empirical

private theorem prior_errors {X : Type} (x : ℕ → X) (y : ℕ → Bool)
    (f : X → Bool) (js : List ℕ) :
    ((js.map (fun j ↦ (x j,y j))).map (fun z ↦ mistake (f z.1) z.2)).sum =
      (Empirical.errors js (f ∘ x) y : ℝ) := by
  induction js with
  | nil => simp [Empirical.errors]
  | cons j js ih =>
    unfold Empirical.errors at *
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih,Function.comp_apply]
    simp [mistake]

/-- B694–708. The shared coin, prior and entire family precede every target and list. -/
theorem prior_family {X H : Type} [Nonempty H] [Countable H] (b : H → X → Bool) :
    ∃ (p : H → ℝ) (A : ℕ → ℝ → Online X), Good p ∧ (∑' i, p i) = 1 ∧
      (∀ T xs, DecisionFibers (fun q ↦ MeasurableSet {z | q z})
        (fun z ↦ toPool (toList (A T z)) xs)) ∧
      ∀ i : H, ∀ T : ℕ, 0 < T → ∀ (x : ℕ → X) (y : ℕ → Bool),
        let js := List.range T
        let L := fun z ↦ (fixedLoss js (toPool (toList (A T z)) (js.map x)) y : ℝ) -
          (Empirical.errors js (b i ∘ x) y : ℝ)
        Integrable L coin ∧ (∫ z, L z ∂coin) ≤ (2 + Real.log (1 / p i)) * Real.sqrt T := by
  obtain ⟨p,hp,hs⟩ := positive_prior H
  let a (T : ℕ) := Classical.choose (individual_online b p hp hs (max T 1) (by omega))
  let w : Weights H := ⟨p,hp⟩
  refine ⟨p,fun T ↦ online (a T) w,hp,hs,?_,?_⟩
  · intro T xs h r ne c
    cases r with
    | nil => exact False.elim (ne rfl)
    | cons j js =>
      let E := {d : Bool | ((⟨j,by simp⟩ : {k // k ∈ j::js}), d) = c}
      exact ask_meas (a T) (xs.take (h.length+1)) h.reverse w 0 1
        (Set.to_countable E).measurableSet
  intro i T ht x y js L
  let l := js.map (fun j ↦ (x j,y j))
  have len : l.length = max T 1 := by simp [l,js,max_eq_left (show 1 ≤ T from ht)]
  have h := ((Classical.choose_spec (individual_online b p hp hs (max T 1) (by omega)))
    l len).2.2 i
  have e : L = fun z ↦ Panels.cost (l.map Prod.snd) (run (a T) z l w 0 1) -
      (l.map (fun u ↦ mistake (b i u.1) u.2)).sum := by
    funext z
    unfold L l
    rw [list_score,← online_to_list,← visible,prior_errors]
    unfold playOnline
    rw [score_actions]
    simp [Function.comp_def]
  rw [e]
  exact ⟨h.1, h.2.trans_eq (by rw [max_eq_left (show 1 ≤ T from ht)])⟩

end C12.Shared
