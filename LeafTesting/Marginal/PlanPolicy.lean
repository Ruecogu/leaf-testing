import LeafTesting.Marginal.PlanLength
import LeafTesting.Protocol.Regret

namespace C12.Panels
open C12.Matrix Empirical OrderPolicy Protocol

def advance : Plan → Observation → Plan
  | .skip t, .skip _ => t
  | .ask l r, .probe _ y => if y then r else l
  | _, _ => .done

/-- The newest observation is at the head, so recover the earlier state first. -/
def replayPlan (t : Plan) : History → Plan
  | [] => t
  | o :: past => advance (replayPlan t past) o

def asks : Plan → Bool
  | .ask _ _ => true
  | _ => false

def policyOf (t : List X → Plan) : PublicList X :=
  ⟨fun inputs past ↦ asks (replayPlan (t inputs) past)⟩

private theorem score_aux (t : Plan) (y : ℕ → Bool) (xs : List ℕ)
    (past : History) (cur : Plan) (eq : replayPlan t past = cur)
    (len : (play cur (xs.map y)).length = xs.length) :
    (score y (ordered (fun h ↦ asks (replayPlan t h)) y past xs) : ℝ) =
      cost (xs.map y) (play cur (xs.map y)) := by
  induction xs generalizing past cur with
  | nil => simp [score,ordered,cost]
  | cons j js ih =>
    cases cur with
    | done => simp [play] at len
    | skip next =>
      have a := ih (.skip j :: past) next (by rw [replayPlan, eq, advance])
        (by simpa [play] using len)
      simp only [ordered,eq,show asks (.skip next) = false from rfl,Bool.false_eq_true,↓reduceIte,score,Nat.cast_add,a,
        List.map_cons,play,cost]
      cases y j <;> simp [Upper.mistake]
    | ask l r =>
      have a := ih (.probe j (y j) :: past) (if y j then r else l)
        (by rw [replayPlan,eq,advance]) (by simpa [play] using len)
      simp only [ordered,eq,show asks (.ask l r) = true from rfl,↓reduceIte,score,Nat.cast_add,a,List.map_cons,play,cost]
      cases y j <;> simp [Upper.mistake]

theorem plan_score (t : List X → Plan) (x : ℕ → X) (y : ℕ → Bool) (xs : List ℕ)
    (v : Valid xs.length (t (xs.map x))) :
    (fixedLoss xs (toPool (policyOf t) (xs.map x)) y : ℝ) =
      cost (xs.map y) (play (t (xs.map x)) (xs.map y)) := by
  unfold fixedLoss Adaptive.play
  rw [list_to_pool_aux, show (fun p ↦ y p || (0 : Fin 4) == 3) = y by funext p; simp]
  exact score_aux (t (xs.map x)) y xs [] _ rfl (v _ (List.length_map y))

end C12.Panels
