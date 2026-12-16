import LeafTesting.Marginal.PurePlans
namespace C12.Panels
open Experts
def Valid (n : ℕ) (t : Plan) := ∀ ys : List Bool, ys.length = n → (play t ys).length = n
def Full (n : ℕ) (D : Draw) := ∀ z, Valid n (D.tree z)
theorem full_empty : Full 0 emptyDraw := by
  intro z ys h
  simp [List.length_eq_zero_iff.mp h,play]
theorem full_sample {A W : Type} (a : Algorithm A W) (xs : List A) (w : W) :
    Full xs.length (sample a xs w) := by
  induction xs generalizing w with
  | nil => exact full_empty
  | cons x xs ih =>
    rw [sample]
    intro z ys hy
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      have len := Nat.succ.inj hy
      cases z with
      | inl z =>
        cases y
        · exact congrArg Nat.succ (ih (a.probe w x false) z.1 ys len)
        · exact congrArg Nat.succ (ih (a.probe w x true) z.2 ys len)
      | inr z => exact congrArg Nat.succ (ih (a.skip w x) z ys len)
end C12.Panels
