import LeafTesting.Information.TranscriptFano

namespace C12.Aux
open Protocol Probe

/-- Run actual feedback until the cut. At a successful cut, the current probe
is already selected but its feedback and the entire suffix use the reference tape. -/
def leafDrive (r : ℕ → Bool) : List (Fin 4) → ℕ → ℕ → Tree ℕ → History
  | [],_,_,_ => []
  | _::_,_,_,.stop => []
  | _::u,n,k,.skip x t => .skip x :: leafDrive r u n k t
  | b::u,n,k,.probe x l t =>
    if n = 0 ∨ k = 0 ∨ (k = 1 ∧ r x = true) then
      drive r .ref (b::u) n k (.probe x l t)
    else
      let y := r x || b == 3
      .probe x y :: leafDrive r u (n-1) (if r x then k-1 else k) (if y then t else l)

private theorem after_cut (r : ℕ → Bool) (u : List (Fin 4)) (n j k : ℕ)
    (t : Tree ℕ) (done : n = 0 ∨ j = 0) :
    drive r .ref u n k t = drive r .aux u n j t := by
  induction u generalizing n j k t with
  | nil => rfl
  | cons b u ih =>
    cases t with
    | stop => rfl
    | skip x t => exact congrArg (.skip x :: ·) (ih _ _ _ t done)
    | probe x l t =>
      have a : active .aux n j = false := by
        cases done with
        | inl h => subst n; rfl
        | inr h => subst j; cases n <;> rfl
      simp only [drive,a,show active .ref n k = false from rfl]
      congr 1
      apply ih
      split <;> omega

/-- Before a final hit only unmarked probes can intervene once k-1 hits
have occurred. Their true and reference feedback coincide on every tape. -/
theorem leaf_drive_eq (r : ℕ → Bool) (u : List (Fin 4)) (n k : ℕ) (t : Tree ℕ) :
    leafDrive r u n k t = drive r .aux u n (k-1) t := by
  induction u generalizing n k t with
  | nil => rfl
  | cons b u ih =>
    cases t with
    | stop => rfl
    | skip x t => exact congrArg (.skip x :: ·) (ih _ _ t)
    | probe x l t =>
      rw [leafDrive]
      split
      next => exact after_cut _ _ _ _ _ _ (by omega)
      next h =>
        have a : (active .aux n (k-1) && r x) = r x := by
          cases hx : r x with
          | false => simp
          | true =>
            have hn : n ≠ 0 := by omega
            have hk : 1 < k := by simp [hx] at h; omega
            cases n <;> cases k <;> try omega
            rename_i k
            cases k <;> first | omega | rfl
        simp only [drive,a,ih]
        cases r x <;> rfl

theorem leaf_tape_law (r : ℕ → Bool) (h n k : ℕ) (t : Tree ℕ) (f : History → ℕ) :
    ((tapes h).map (fun u ↦ f (leafDrive r u n k t))).sum = law r .aux h n (k-1) t f := by
  simp only [leaf_drive_eq,tape_law]


/-- The event is decided when the last required marked probe is chosen,
even if its feedback would change all subsequent choices. -/
theorem leaf_coupled_win (r : ℕ → Bool) (u : List (Fin 4)) (n k : ℕ) (t : Tree ℕ) :
    win r n k (drive r .aux u n (k-1) t) = win r n k (drive r .actual u n k t) := by
  induction u generalizing n k t with
  | nil => rfl
  | cons b u ih =>
    cases k with
    | zero => simp [win]
    | succ k =>
      cases n with
      | zero => simp [win,hits]
      | succ n =>
        cases t with
        | stop => rfl
        | skip x t => exact ih (n+1) (k+1) t
        | probe x l t =>
          have e (y : Bool) (h : History) :
              win r (n+1) (k+1) (.probe x y::h) = win r n (if r x then k else k+1) h := by
            cases z : r x <;> simp [win,hits,probePositions,z]
          cases hx : r x with
          | false =>
            simp only [drive,e,hx,Bool.and_false,Bool.false_or,Bool.false_eq_true,
              ↓reduceIte,Nat.succ_sub_one]
            exact ih n (k+1) _
          | true =>
            cases k with
            | zero => simp [drive,hx,win,hits,probePositions]
            | succ k =>
              simp only [drive,e,hx,Nat.succ_sub_one,active,Bool.and_true,
                Bool.true_or,↓reduceIte]
              exact ih n (k+1) _

theorem leaf_switch_preserves (r : ℕ → Bool) (h n k : ℕ) (t : Tree ℕ) :
    law r .aux h n (k-1) t (win r n k) = law r .actual h n k t (win r n k) := by
  rw [← leaf_tape_law,← tape_law]
  simp only [leaf_drive_eq,leaf_coupled_win]

theorem leaf_coupled_event (r : Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (π : Policy) (n k : Nat) :
    (law r .aux xs.length n (k-1) (compile π xs.length [] xs) (win r n k):ℝ) / 4^xs.length =
      chance xs n k π r r := by
  rw [leaf_switch_preserves,← switch_preserves,coupled_event r xs nd]

theorem leaf_likelihood (r : ℕ → Bool) (h n k : ℕ) (t : Tree ℕ) (u : History)
    [DecidableEq History] (hu : u ∈ leaves h t) :
    let f := fun l : History ↦ if l = u then 1 else 0
    let b := law (fun _ ↦ false) .ref h n k t f
    0 < b ∧ (law r .aux h n (k-1) t f : ℝ)/b = ratio r n (k-1) u ∧
      ratio r n (k-1) u ≤ 4^(k-1) := by
  intro f b
  unfold b
  rw [ref_same (fun _ ↦ false) h n (k-1) k t f]
  exact likelihood r h n (k-1) t u hu

theorem leaf_path_event_ratio (r : ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (π : Policy) (n k : ℕ) :
    chance xs n k π r r ≤ 4^(k-1) * chance xs n k π r (fun _ ↦ false) := by
  rw [← leaf_coupled_event r xs nd,← reference_event r xs nd,← mul_div_assoc,
    ref_same (fun _ ↦ false) xs.length n (k-1) k]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ratio_dom r xs.length n (k-1) (compile π xs.length [] xs) (win r n k)

end C12.Aux
