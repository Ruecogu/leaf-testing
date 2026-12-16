import LeafTesting.Information.SwitchTape
namespace C12.Aux
open Protocol

def both : Policy
  | _, [], ne => False.elim (ne rfl)
  | _, x::_, _ => (⟨x,by simp⟩,true)

def alt : History → ℕ
  | [.probe 0 true,.probe 1 true] => 1
  | _ => 0

/-- The two laws agree on the success probability, but not on its intersections
with every transcript event. Both probes are legal, on both branches. -/
theorem success_not_truthful :
    let t := compile both 2 [] [0,1]
    let r := fun _ : ℕ ↦ true
    let w := win r 2 1
    let f := fun l ↦ w l * alt l
    law r .actual 2 2 1 t w = law r .aux 2 2 1 t w ∧
    law r .actual 2 2 1 t f = 16 ∧ law r .aux 2 2 1 t f = 4 ∧
    law (fun _ ↦ false) .ref 2 2 1 t f = 1 ∧
    law r .aux 2 2 1 t f ≠ law r .actual 2 2 1 t f ∧
    4^1 * law (fun _ ↦ false) .ref 2 2 1 t f < law r .actual 2 2 1 t f := by
  decide

theorem tape_size (h : ℕ) : (tapes h).length = 4^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [tapes,ih,pow_succ]; omega

end C12.Aux
