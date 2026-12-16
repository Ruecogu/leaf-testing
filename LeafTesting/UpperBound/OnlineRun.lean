import LeafTesting.UpperBound.Grid

noncomputable section
namespace C12.Upper
open Protocol OrderPolicy Regret C12.Matrix Empirical
variable (T : Nat) (M : List Mask) (γ : ℝ)

def bump (w : Wts) (b : Tips) (y : Bool) : Wts :=
  update w b (γ*sign y / rate T γ (share M w b))

def path (b : Nat → Tips) (y : Nat → Bool) :
    List Nat → Wts → List Nat → ℝ
  | [], _, _ => 0
  | j::js, w, tape =>
    if tape.headD 0 < cut T γ (share M w (b j)) then
      mistake true (y j) + path b y js (bump T M γ w (b j) (y j)) tape.tail
    else mistake false (y j) + path b y js w tape.tail

def past (inputs : List X) : History → Wts
  | [] => fun _ ↦ 1
  | .skip _ :: h => past inputs h
  | .probe _ y :: h => bump T M γ (past inputs h) (tips (inputs.take (h.length+1))) y

theorem past_take (inputs : List X) (h : History) (j : Nat) (hj : h.length ≤ j) :
    past T M γ (inputs.take j) h = past T M γ inputs h := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [List.length_cons] at hj
    cases a <;> simp only [past,ih (by omega),List.take_take,Nat.min_eq_left hj]

def online (tape : List Nat) : Online X :=
  ⟨fun inputs h ↦ decide ((tape.drop h.length).headD 0 <
    cut T γ (share M (past T M γ inputs h) (tips inputs)))⟩

def forecast (inputs : List X) (j : Nat) := tips (inputs.take (j+1))

theorem simulation (inputs : List X) (y : Nat → Bool) (tape : List Nat)
    (js : List Nat) (h : History) (tail : js = List.range' h.length js.length) :
    (score y (ordered (fun hist ↦ (online T M γ tape).choose
        (inputs.take (hist.length+1)) hist) y h js) : ℝ) =
      path T M γ (forecast inputs) y js (past T M γ inputs h) (tape.drop h.length) := by
  induction js generalizing h with
  | nil => simp [ordered,score,path]
  | cons j js ih =>
    rw [List.length_cons,List.range'_succ,List.cons.injEq] at tail
    obtain ⟨rfl',e⟩ := tail
    subst j
    rw [ordered,path]
    have dec : (online T M γ tape).choose (inputs.take (h.length+1)) h = true ↔
        (tape.drop h.length).headD 0 < cut T γ (share M (past T M γ inputs h)
          (forecast inputs h.length)) := by
      simp only [online, past_take T M γ inputs h _ (Nat.le_succ _),forecast,decide_eq_true_eq]
    simp only [dec]
    split
    · rw [score,Nat.cast_add,ih (.probe h.length (y h.length)::h) e,past,List.length_cons]
      simp only [List.tail_drop,forecast]
      congr 1
      cases y h.length <;> simp [mistake]
    · rw [score,Nat.cast_add,ih (.skip h.length::h) e,past,List.length_cons]
      simp only [List.tail_drop]
      congr 1
      cases y h.length <;> simp [mistake]

theorem play_path (x : Nat → X) (y : Nat → Bool) (tape : List Nat) :
    single T (toPool (toList (online T M γ tape))) (x,y) =
      path T M γ (forecast ((List.range T).map x)) y (List.range T) (fun _ ↦ 1) tape -
      (Q predict x (List.range T) y : ℝ) := by
  have h := simulation T M γ ((List.range T).map x) y tape (List.range T) []
    (by simp [List.range_eq_range'])
  simp only [List.length_nil,List.drop_zero,past] at h
  unfold single
  rw [list_score,← online_to_list]
  simp only [playOnline,List.map_take]
  rw [h]

end C12.Upper
