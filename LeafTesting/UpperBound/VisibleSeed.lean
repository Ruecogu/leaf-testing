import LeafTesting.UpperBound.SharedExpert
import LeafTesting.Marginal.PlanPolicy

namespace C12.Shared
open Experts Protocol OrderPolicy Empirical MeasureTheory Panels
variable {X W : Type} (a : Algorithm X W)
noncomputable section

/-- Replay visible observations in chronological order. A skipped label has no slot. -/
def ask (z : ℝ) : List X → History → W → ℝ → ℝ → Bool
  | [], _, _, _, _ => false
  | x::_, [], w,u,v => decide (z ≤ u + (v-u)*a.prob w x)
  | x::xs, .skip _ :: h,w,u,v => ask z xs h (a.skip w x) (u+(v-u)*a.prob w x) v
  | x::xs, .probe _ y :: h,w,u,v => ask z xs h (a.probe w x y) u (u+(v-u)*a.prob w x)

def online (w : W) (z : ℝ) : Online X :=
  ⟨fun xs h ↦ ask a z xs h.reverse w 0 1⟩

theorem ask_take (z : ℝ) (xs : List X) (h : History) (w : W) (u v : ℝ) :
    ask a z (xs.take (h.length+1)) h w u v = ask a z xs h w u v := by
  induction h generalizing w xs u v with
  | nil => cases xs <;> rfl
  | cons o h ih => cases o <;> cases xs <;> simp [ask,ih]

theorem ask_meas (xs : List X) (h : History) (w : W) (u v : ℝ) :
    Measurable (fun z ↦ ask a z xs h w u v) := by
  induction h generalizing w xs u v with
  | nil =>
    cases xs with
    | nil => exact measurable_const
    | cons x xs =>
      simp only [ask]
      have e (z : ℝ) : decide (z ≤ u + (v-u)*a.prob w x) =
          if z ≤ u + (v-u)*a.prob w x then true else false := by split <;> simp_all
      simp only [e]
      exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  | cons o h ih =>
    cases o <;> cases xs <;> simp only [ask] <;> first | exact measurable_const | apply ih

def actions : History → List Bool
  | [] => []
  | .skip _ :: h => false :: actions h
  | .probe _ _ :: h => true :: actions h

theorem visible_aux (z : ℝ) (js : List ℕ) (x : ℕ → X) (y : ℕ → Bool)
    (w : W) (u v : ℝ) (hist : History) (choose : History → Bool)
    (eq : ∀ h : List Observation, choose (h ++ (hist : List Observation)) = ask a z (js.map x) h.reverse w u v) :
    actions (ordered choose y hist js) = run a z (js.map (fun j ↦ (x j,y j))) w u v := by
  induction js generalizing w u v hist with
  | nil => rfl
  | cons j js ih =>
    have dec := eq []
    simp only [List.nil_append,List.map_cons,List.reverse_nil,ask] at dec
    rw [ordered,dec,List.map_cons,run]
    simp only [decide_eq_true_eq]
    split
    · rw [actions]
      congr 1
      apply ih
      intro h
      have q := eq ((h : List Observation) ++ [.probe j (y j)])
      rw [List.reverse_append,List.append_assoc] at q
      exact q
    · rw [actions]
      congr 1
      apply ih
      intro h
      have q := eq ((h : List Observation) ++ [.skip j])
      rw [List.reverse_append,List.append_assoc] at q
      exact q

theorem visible (z : ℝ) (js : List ℕ) (x : ℕ → X) (y : ℕ → Bool) (w : W) :
    actions (playOnline (online a w z) x y js) =
      run a z (js.map (fun j ↦ (x j,y j))) w 0 1 := by
  apply visible_aux
  intro h
  simpa [online,List.map_take] using ask_take a z (js.map x) h.reverse w 0 1

theorem online_kernel (js : List ℕ) (x : ℕ → X) (y : ℕ → Bool) (w : W)
    (f : List Bool → ℝ) :
    let F := fun z ↦ f (actions (playOnline (online a w z) x y js))
    Integrable F coin ∧ (∫ z, F z ∂coin) = kernel a (js.map (fun j ↦ (x j,y j))) w f := by
  simp only [visible]
  exact shared _ _ _ _

end
end C12.Shared
