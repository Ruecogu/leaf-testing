import LeafTesting.Construction.MatrixLaw
namespace C12.Matrix
variable {A I : Type}

def penalty (f : I → A → Nat) : List I → A → Nat
  | [], _ => 0
  | i::is, a => f i a + penalty f is a

theorem penalty_bound (P : Law A) (f : I → A → Nat) (is : List I) (B : Nat)
    (h : ∀ i ∈ is, 4*B*P.E (f i) ≤ P.mass) :
    4*B*P.E (penalty f is) ≤ is.length*P.mass := by
  induction is with
  | nil =>
    change 4*B*P.E (fun _ ↦ 0) ≤ _
    rw [P.const]; simp
  | cons i is ih =>
    change 4*B*P.E (fun a ↦ f i a + penalty f is a) ≤ _
    rw [P.add,Nat.mul_add,List.length_cons,Nat.succ_mul is.length,Nat.add_comm (_*P.mass)]
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)))

theorem quarter (P : Law A) (f : I → A → Nat) (is : List I) (B : Nat) (pos : 0 < B)
    (len : is.length ≤ B) (h : ∀ i ∈ is, 4*B*P.E (f i) ≤ P.mass) :
    4*P.E (penalty f is) ≤ P.mass := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc,Nat.mul_comm B 4]
  exact Nat.le_trans (penalty_bound P f is B h) (Nat.mul_le_mul_right _ len)

theorem no_penalty (f : I → A → Nat) (is : List I) (a : A)
    (zero : penalty f is a = 0) (i : I) (hi : i ∈ is) : f i a = 0 := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rw [penalty] at zero
    rcases List.mem_cons.mp hi with rfl|h
    · omega
    · exact ih (by omega) h

theorem simultaneous (P : Law A) (pos : 0 < P.mass) (f g h : A → Nat)
    (b : 4*P.E f ≤ P.mass) (c : 4*P.E g ≤ P.mass) (d : 4*P.E h ≤ P.mass) :
    ∃ a, f a = 0 ∧ g a = 0 ∧ h a = 0 := by
  apply Classical.byContradiction
  intro neg
  have le := P.mono (fun _ ↦ 1) (fun a ↦ f a + g a + h a) (by
    intro a
    have no : ¬ (f a = 0 ∧ g a = 0 ∧ h a = 0) := fun x ↦ neg ⟨a,x⟩
    omega)
  rw [P.add,P.add] at le
  change P.mass ≤ _ at le
  omega

end C12.Matrix
