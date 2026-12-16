import LeafTesting.LowerBound.BernoulliPool
import LeafTesting.UpperBound.CorMain

namespace C12.Matrix.Ber
open Dim Empirical Protocol OrderPolicy
open Upper (Mask Wts Tips mistake bump cut share path)
noncomputable section

/-- Replay the Bernoulli class on the observed prefix only. -/
def tips (inputs : List X) (m : Mask) : Bool :=
  (expert predict (fun _ ↦ True) m inputs).getLast?.getD false

private theorem expert_take (xs : List X) (h : H → Prop) (m : Mask) (n : Nat) :
    expert predict h m (xs.take n) = (expert predict h m xs).take n := by
  induction xs generalizing h m n with
  | nil => simp [expert]
  | cons x xs ih =>
    cases n with
    | zero => simp [expert]
    | succ n => simp only [List.take_succ_cons,expert,ih]

theorem tips_best (T d : Nat) (hd : HasDim predict (fun _ ↦ True) d)
    (x : Nat → X) (y : Nat → Bool) :
    ∃ i ∈ masks T d, rs (List.range T) (fun j ↦
      mistake (tips (((List.range T).take (j+1)).map x) i) (y j)) =
        (Q predict x (List.range T) y : ℝ) := by
  let b := best predict x (List.range T) y
  have bound : ¬ Shat predict (d+1) (fun _ ↦ True) := fun e ↦
    Nat.not_succ_le_self _ (hd.2 _ e)
  obtain ⟨i,l,c,e⟩ := expert_cover predict b ((List.range T).map x) bound True.intro
  refine ⟨i,(mem_masks i _ _).mpr ⟨by simpa using l,c⟩,?_⟩
  have eq (j : Nat) (hj : j ∈ List.range T) :
      tips (((List.range T).take (j+1)).map x) i = predict b (x j) := by
    have le : j + 1 ≤ T := List.mem_range.mp hj
    unfold tips
    rw [List.map_take, expert_take, e, ← List.map_take, ← List.map_take,
      List.take_range, min_eq_left le]
    simp [List.getLast?_range]
  let f := fun j ↦ if predict b (x j) == y j then (0 : Nat) else 1
  refine Eq.trans ?_ (rs_cast (List.range T) f)
  unfold rs
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [eq j hj]
  simp [f,mistake]


variable (T : Nat) (M : List Mask) (γ : ℝ)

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
    (fixedLoss (List.range T) (toPool (toList (online T M γ tape)) ((List.range T).map x)) y : ℝ) -
      (Q predict x (List.range T) y : ℝ) =
      path T M γ (forecast ((List.range T).map x)) y (List.range T) (fun _ ↦ 1) tape -
      (Q predict x (List.range T) y : ℝ) := by
  have h := simulation T M γ ((List.range T).map x) y tape (List.range T) []
    (by simp [List.range_eq_range'])
  simp only [List.length_nil,List.drop_zero,past] at h
  rw [list_score,← online_to_list]
  simp only [playOnline,List.map_take]
  rw [h]


end
end C12.Matrix.Ber
