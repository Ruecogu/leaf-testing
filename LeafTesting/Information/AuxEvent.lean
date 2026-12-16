import LeafTesting.Information.AuxLaw
namespace C12.Aux
open Protocol

def realMode : Mode → Bool
  | .ref => false
  | _ => true

private theorem probe_win (r : Nat → Bool) (n k p : Nat) (b : Bool) :
    (fun l ↦ win r (n+1) (k+1) (.probe p b :: l)) =
      win r n (if r p then k else k+1) := by
  funext l
  cases e : r p <;> simp [win,probePositions,hits,e]

theorem law_win (r : Nat → Bool) (m : Mode) (h n k : Nat) (t : Tree Nat) :
    law r m h n k t (win r n k) = mass r (realMode m) h n k t := by
  induction h generalizing n k t with
  | zero => cases k <;> simp [law,win,hits,probePositions,mass]
  | succ h ih =>
    cases k with
    | zero =>
      have a : win r n 0 = fun _ ↦ 1 := by funext l; simp [win]
      rw [a,norm,mass,mul_one]
    | succ k =>
      cases n with
      | zero =>
        have a : win r 0 (k+1) = fun _ ↦ 0 := by funext l; simp [win,hits]
        rw [a,norm,mass,mul_zero]
      | succ n =>
        cases t with
        | stop => simp [law,win,hits,probePositions,mass]
        | skip p t =>
          rw [law,mass]
          exact congrArg (4 * ·) (ih (n+1) (k+1) t)
        | probe p z o =>
          have act : active m (n+1) (k+1) = realMode m := by cases m <;> rfl
          simp only [law, Nat.succ_sub_one, probe_win, ih, act]
          cases e : r p with
          | false => simp [mass,e]
          | true =>
            cases k with
            | zero =>
              cases m <;> simp [mass,e,realMode,pow_succ] <;> ring
            | succ k => simp [mass,e]

theorem aux_actual (r : Nat → Bool) (h n k : Nat) (t : Tree Nat) :
    law r .aux h n k t (win r n k) = law r .actual h n k t (win r n k) := by
  rw [law_win,law_win]
  rfl

end C12.Aux
