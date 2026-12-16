import LeafTesting.Dimension.Dimension

namespace C12.Dim
variable {X I : Type} (h : I → X → Bool)

def branch (H : I → Prop) (x : X) (y : Bool) (i : I) : Prop :=
  H i ∧ h i x = y

/-- Predict true exactly when the true child shatters some depth the false child
    cannot. Equal depth profiles (including two empty children) predict false. -/
noncomputable def soa (H : I → Prop) (x : X) : Bool := by
  classical
  exact decide (∃ m, Shat h m (branch h H x true) ∧ ¬ Shat h m (branch h H x false))

theorem branch_bound {H : I → Prop} {d : Nat} (bound : ¬ Shat h (d+1) H)
    (x : X) (y : Bool) : ¬ Shat h (d+1) (branch h H x y) :=
  fun s ↦ bound (shat_widen h (d+1) _ _ s (fun _ hi ↦ hi.1))

theorem soa_drop {H : I → Prop} {d : Nat} (bound : ¬ Shat h (d+1) H)
    (x : X) (y : Bool) (wrong : soa h H x ≠ y) : ¬ Shat h d (branch h H x y) := by
  classical
  intro s
  cases y with
  | true =>
    have f : ¬ Shat h d (branch h H x false) := fun t ↦ bound ⟨x,t,s⟩
    exact wrong (by unfold soa; exact decide_eq_true ⟨d,s,f⟩)
  | false =>
    have good : soa h H x = true := by cases e : soa h H x <;> simp_all
    unfold soa at good
    obtain ⟨m, u, v⟩ := of_decide_eq_true good
    by_cases le : m ≤ d
    · exact v (depth_down h m (d-m) _ (by rwa [Nat.add_sub_of_le le]))
    · have le' : d ≤ m := by omega
      exact bound ⟨x,s,depth_down h d (m-d) _ (by rwa [Nat.add_sub_of_le le'])⟩

theorem soa_zero {H : I → Prop} (bound : ¬ Shat h 1 H) (x : X) (y : Bool)
    (wrong : soa h H x ≠ y) : ¬ ∃ i, branch h H x y i :=
  soa_drop h bound x y wrong

end C12.Dim

namespace C12.Dim
variable {X I : Type} (h : I → X → Bool)

/-- Full-label comparison path only. An expert can replay it by flipping exactly
    on the disagreement rounds, without needing the target at prediction time. -/
noncomputable def soaMistakes (i : I) : (I → Prop) → List X → Nat
  | _, [] => 0
  | H, x :: xs =>
    (if soa h H x = h i x then 0 else 1) +
      soaMistakes i (branch h H x (h i x)) xs

theorem soa_mistakes_le (i : I) (xs : List X) {H : I → Prop} {d : Nat}
    (bound : ¬ Shat h (d+1) H) (hi : H i) : soaMistakes h i H xs ≤ d := by
  induction xs generalizing H d with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have next : branch h H x (h i x) i := ⟨hi,rfl⟩
    rw [soaMistakes]
    split
    · simpa using ih (branch_bound h bound x (h i x)) next
    next wrong =>
      cases d with
      | zero => exact False.elim (soa_zero h bound x _ wrong ⟨i,next⟩)
      | succ d =>
        have q := ih (soa_drop h bound x _ wrong) next
        omega

end C12.Dim
