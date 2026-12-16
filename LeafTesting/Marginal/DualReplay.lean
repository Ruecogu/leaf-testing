import LeafTesting.Marginal.Dual
namespace C12.Dual
open C12.Matrix Upper Protocol Empirical Adaptive
theorem replay (T : Nat) (a : Advice) (y : Nat → Bool) (tape : List Nat)
    (js : List Nat) (h : History) :
    (score y (execute (policy T a tape) y (fun _ => 0) js.length h js):ℝ) =
    run T a y js (wealth T a h) (tape.drop h.length) := by
  induction js generalizing h with
  | nil => simp [execute,score,run]
  | cons j js ih =>
    simp only [List.length_cons,execute,List.cons_ne_nil,↓reduceDIte,policy,List.erase_cons_head,
      decide_eq_true_eq,run]
    split
    · simp only [score,Nat.cast_add,ih,wealth,List.length_cons,
        List.tail_drop]
      cases hy : y j <;> simp [mistake]
    · simp only [score,Nat.cast_add,ih,wealth,List.length_cons,List.tail_drop]
      cases hy : y j <;> simp [mistake]

theorem replay_loss (T : Nat) (a : Advice) (y : Nat → Bool) (tape : List Nat) :
    (fixedLoss (List.range T) (policy T a tape) y:ℝ) =
    run T a y (List.range T) (fun _ _ => 1) tape := by
  simpa [fixedLoss,play,wealth] using replay T a y tape (List.range T) []

end C12.Dual
