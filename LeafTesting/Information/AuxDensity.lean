import LeafTesting.Information.AuxLaw
namespace C12.Aux
open Protocol

private theorem ref_k (h n k j : Nat) (t : Tree Nat) (f : History → Nat) :
    law (fun _ ↦ false) .ref h n k t f = law (fun _ ↦ false) .ref h n j t f := by
  induction h generalizing n t f with
  | zero => rfl
  | succ h ih => cases t <;> simp [law,ih]

theorem dominated (r : Nat → Bool) (h n k : Nat) (t : Tree Nat) (f : History → Nat) :
    law r .aux h n k t f ≤ 4^k * law (fun _ => false) .ref h n k t f := by
  induction h generalizing n k t f with
  | zero =>
    simp only [law]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  | succ h ih =>
    cases t with
    | stop =>
      simp only [law]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    | skip p t =>
      simp only [law]
      rw [Nat.mul_left_comm (4^k)]
      exact Nat.mul_le_mul_left 4 (ih n k t _)
    | probe p z o =>
      let j := if r p then k-1 else k
      let f0 := fun l ↦ f (.probe p false :: l)
      let f1 := fun l ↦ f (.probe p true :: l)
      let b := fun t g ↦ law (fun _ ↦ false) .ref h (n-1) k t g
      have step (t : Tree Nat) (g : History → Nat) :
          law r .aux h (n-1) j t g ≤ 4^j * b t g := by
        have a := ih (n-1) j t g
        rw [ref_k h (n-1) j k] at a
        exact a
      have plus : 3 * b z f0 + b o f1 ≥ b o f1 := Nat.le_add_left _ _
      simp only [law,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      split
      next act =>
        obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp act
        have hk : 0 < k := by cases k <;> cases n <;> simp [active] at a ⊢
        have eq : 4 * 4^j = 4^k := by
          unfold j
          rw [ite_eq_left c,Nat.mul_comm,← Nat.pow_succ,show (k-1).succ = k by omega]
        have le := Nat.mul_le_mul_left 4 (step o f1)
        rw [← Nat.mul_assoc,eq] at le
        exact le.trans (Nat.mul_le_mul_left _ plus)
      next =>
        have le := Nat.add_le_add (Nat.mul_le_mul_left 3 (step z f0)) (step o f1)
        rw [Nat.mul_left_comm 3,← Nat.mul_add] at le
        exact le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (show j ≤ k by unfold j; split <;> omega)))

/-- With n = 2 and k = 1, demanding both positive labels gives mass 16 versus 1. -/
theorem actual_exceeds :
    let t : Tree Nat := .probe 0 .stop (.probe 1 .stop .stop)
    let f : History → Nat := fun l ↦ match l with
      | [.probe 0 true, .probe 1 true] => 1
      | _ => 0
    FreshTree [] t ∧
      law (fun _ ↦ true) .actual 2 2 1 t f = 16 ∧
      law (fun _ ↦ false) .ref 2 2 1 t f = 1 ∧
      4^1 * law (fun _ ↦ false) .ref 2 2 1 t f < law (fun _ ↦ true) .actual 2 2 1 t f := by
  refine ⟨by simp [FreshTree], ?_⟩
  decide

end C12.Aux
