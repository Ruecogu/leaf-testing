import LeafTesting.UpperBound.VisibleSeed
import LeafTesting.LowerBound.BernoulliRegret
namespace C12.Shared
open MeasureTheory Experts C12.Matrix Empirical Protocol OrderPolicy Panels
variable {W : Type} (a : Algorithm X W) (w : W)
noncomputable section

def learner : Learner ℝ := fun z ↦ toPool (toList (online a w z))

theorem legal : Admissible (learner a w) := by
  intro xs h r ne c
  cases r with
  | nil => exact False.elim (ne rfl)
  | cons j js =>
    let E := {b : Bool | ((⟨j,by simp⟩ : {k // k ∈ j::js}), b) = c}
    exact ask_meas a (xs.take (h.length+1)) h.reverse w 0 1 (Set.to_countable E).measurableSet

theorem score_actions (choose : History → Bool) (y : ℕ → Bool) (h : History) (js : List ℕ) :
    (score y (ordered choose y h js) : ℝ) =
      Panels.cost (js.map y) (actions (ordered choose y h js)) := by
  induction js generalizing h with
  | nil => simp [ordered,score,Panels.cost]
  | cons j js ih =>
    rw [ordered]
    split <;> simp only [score,Nat.cast_add,actions,List.map_cons,Panels.cost,ih] <;>
      cases y j <;> simp [Upper.mistake]

theorem expected_loss (js : List ℕ) (x : ℕ → X) (y : ℕ → Bool) :
    let L := fun z ↦ (fixedLoss js (learner a w z (js.map x)) y : ℝ)
    Integrable L coin ∧ (∫ z, L z ∂coin) = expected a (js.map (fun j ↦ (x j,y j))) w := by
  intro L
  have e : L = fun z ↦ Panels.cost (js.map y) (actions (playOnline (online a w z) x y js)) := by
    funext z
    unfold L learner
    rw [list_score,← online_to_list]
    exact score_actions _ _ _ _
  rw [e]
  obtain ⟨hi,q⟩ := online_kernel a js x y w (Panels.cost (js.map y))
  exact ⟨hi,q.trans (by simpa [Function.comp_def] using kernel_cost a (js.map (fun j ↦ (x j,y j))) w 0)⟩

theorem online_risk (T : ℕ) :
    (fun g : Regret.Game ↦ expected a ((List.range T).map (fun j ↦ (g.1 j,g.2 j))) w -
      (Q Ber.predict g.1 (List.range T) g.2 : ℝ)) ∈ Ber.risks .online T := by
  refine ⟨ℝ,inferInstance,coin,prob,learner a w,legal a w,fun z ↦ ⟨online a w z,rfl⟩,?_⟩
  intro g
  obtain ⟨hi,e⟩ := expected_loss a w (List.range T) g.1 g.2
  unfold Ber.single
  rw [integral_sub hi (integrable_const _),e,integral_const,probReal_univ,one_smul]

end
end C12.Shared
