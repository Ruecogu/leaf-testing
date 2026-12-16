import LeafTesting.Information.VisibleAlphabet
namespace C12.Aux
open Protocol

def ratio (r : ℕ → Bool) : ℕ → ℕ → History → ℕ
  | _,_,[] => 1
  | n,k,.skip _::l => ratio r n k l
  | n,k,.probe x y::l =>
    (if active .aux n k && r x then (if y then 4 else 0) else 1) *
    ratio r (n-1) (if r x then k-1 else k) l

theorem ratio_le (r : ℕ → Bool) (n k : ℕ) (l : History) : ratio r n k l ≤ 4^k := by
  induction l generalizing n k with
  | nil => exact Nat.one_le_pow _ _ (by decide)
  | cons a l ih =>
    cases a with
    | skip x => exact ih n k
    | probe x y =>
      rw [ratio]
      split
      next h =>
        obtain ⟨ha,hx⟩ := Bool.and_eq_true_iff.mp h
        cases k with
        | zero => cases n <;> simp [active] at ha
        | succ k =>
          simp only [hx,↓reduceIte,Nat.succ_sub_one]
          rw [pow_succ']
          exact Nat.mul_le_mul (by split <;> decide) (ih _ _)
      next =>
        rw [one_mul]
        exact (ih _ _).trans (Nat.pow_le_pow_right (by decide) (by split <;> omega))

theorem scale_law (r : ℕ → Bool) (m : Mode) (h n k : ℕ) (t : Tree ℕ)
    (c : ℕ) (f : History → ℕ) :
    law r m h n k t (fun l ↦ c*f l) = c * law r m h n k t f := by
  induction h generalizing n k t f with
  | zero => rfl
  | succ h ih =>
    cases t <;> simp only [law,ih] <;> (try split) <;> ring

theorem density (r : ℕ → Bool) (h n k : ℕ) (t : Tree ℕ) (f : History → ℕ) :
    law r .aux h n k t f =
      law (fun _ ↦ false) .ref h n k t (fun l ↦ ratio r n k l * f l) := by
  induction h generalizing n k t f with
  | zero => simp [law,ratio]
  | succ h ih =>
    cases t with
    | stop => simp [law,ratio]
    | skip x t => simp only [law,ratio,ih]
    | probe x l u =>
      let j := if r x then k-1 else k
      have step (v : Tree ℕ) (y : Bool) (c : ℕ) :
          law (fun _ ↦ false) .ref h (n-1) k v
            (fun w ↦ c * ratio r (n-1) j w * f (.probe x y::w)) =
          c * law r .aux h (n-1) j v (fun w ↦ f (.probe x y::w)) := by
        simp only [Nat.mul_assoc]
        rw [scale_law,ih]
        congr 1
        exact ref_same (fun _ ↦ false) _ _ j k _ _
      simp only [law,ratio,show active .ref n k = false by rfl,
        Bool.false_and,Bool.false_eq_true,↓reduceIte]
      unfold j at step
      rw [step,step]
      split <;> simp_all only [Nat.zero_mul,Nat.mul_zero,
        Nat.one_mul,Nat.zero_add]

theorem atom_ratio (r : ℕ → Bool) (h n k : ℕ) (t : Tree ℕ) (u : History)
    [DecidableEq History] :
    law r .aux h n k t (fun l ↦ if l = u then 1 else 0) =
      ratio r n k u * law (fun _ ↦ false) .ref h n k t (fun l ↦ if l = u then 1 else 0) := by
  rw [density,← scale_law]
  apply law_on
  intro l _
  by_cases e : l = u <;> simp [e]

theorem ref_mono (h n k : ℕ) (t : Tree ℕ) (f g : History → ℕ)
    (le : ∀ u, f u ≤ g u) :
    law (fun _ ↦ false) .ref h n k t f ≤ law (fun _ ↦ false) .ref h n k t g := by
  induction h generalizing n t f g with
  | zero => exact le []
  | succ h ih =>
    cases t with
    | stop => exact Nat.mul_le_mul_left _ (le [])
    | skip x t => exact Nat.mul_le_mul_left 4 (ih n t _ _ (fun l ↦ le (.skip x::l)))
    | probe x l u =>
      simp only [law,active,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 (ih (n-1) l _ _ (fun w ↦ le (.probe x false::w))))
        (ih (n-1) u _ _ (fun w ↦ le (.probe x true::w)))

theorem ratio_dom (r : ℕ → Bool) (h n k : ℕ) (t : Tree ℕ) (f : History → ℕ) :
    law r .aux h n k t f ≤ 4^k * law (fun _ ↦ false) .ref h n k t f := by
  rw [density,← scale_law]
  exact ref_mono _ _ _ _ _ _ (fun u ↦ Nat.mul_le_mul_right _ (ratio_le r n k u))

theorem likelihood (r : ℕ → Bool) (h n k : ℕ) (t : Tree ℕ) (u : History)
    [DecidableEq History] (hu : u ∈ leaves h t) :
    let f := fun l : History ↦ if l = u then 1 else 0
    let b := law (fun _ ↦ false) .ref h n k t f
    0 < b ∧ (law r .aux h n k t f : ℝ)/b = ratio r n k u ∧ ratio r n k u ≤ 4^k := by
  intro f b
  have hp : 0 < b := ref_positive _ _ _ _ f u hu (by simp [f])
  refine ⟨hp,?_,ratio_le _ _ _ _⟩
  rw [show law r .aux h n k t f = ratio r n k u * b from atom_ratio _ _ _ _ _ _,Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)]
end C12.Aux
