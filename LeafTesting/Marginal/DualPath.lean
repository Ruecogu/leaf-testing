import LeafTesting.Marginal.Dual

namespace C12.Dual
open Upper C12.Matrix Sampling

private theorem split_pot (a : Advice) (i : Bool → Mask) (w : State) (u : Bool) :
    valPot a i w = pot (a.M u) (i u) (w u)/a.g u +
      pot (a.M (!u)) (i (!u)) (w (!u))/a.g (!u) := by
  cases u
  · rfl
  · exact add_comm _ _

theorem run_bound (T : Nat) (ht : 0<T) (a : Advice) (i : Bool → Mask)
    (hi : ∀ u, i u ∈ a.M u) (hg : ∀ u, 0 < a.g u) (gu : ∀ u, a.g u < 1)
    (y : Nat → Bool) (js : List Nat) (w : State) (hw : ∀ u j, 0 < w u j) :
    gridAvg T js.length (run T a y js w) ≤
      rs js (fun j => mistake (a.b j (i (a.side j))) (y j)) + valPot a i w +
      rs js (fun j => 2*a.g (a.side j)+1/(T:ℝ)) := by
  induction js generalizing w with
  | nil =>
    have h (u : Bool) := div_nonneg (pot_nonneg _ _ (hi u) _ (hw u)) (hg u).le
    simpa [gridAvg,draws,rs,run,valPot] using add_nonneg (h false) (h true)
  | cons j js ih =>
    let u := a.side j
    let c := probCut T a w j
    let r := (c:ℝ)/T
    let wp := changeW T a w j (y j)
    let v := bump T (a.M u) (a.g u) (w u) (a.b j) (y j)
    let p := fun z ↦ pot (a.M u) (i u) z / a.g u
    let other := pot (a.M (!u)) (i (!u)) (w (!u))/a.g (!u)
    let target := fun t ↦ mistake (a.b t (i (a.side t))) (y t)
    let err := fun t ↦ 2*a.g (a.side t)+1/(T:ℝ)
    let rest := rs js target + other + rs js err
    have yes_eq : wp u = v := Function.update_self _ _ _
    have no_eq : wp (!u) = w (!u) := Function.update_of_ne (by cases u <;> decide : (!u) ≠ u) _ _
    have hp (s : Bool) (b : Mask) : 0 < wp s b := by
      by_cases hs : s = u
      · rw [hs,yes_eq]
        exact mul_pos (hw u b) (Real.exp_pos _)
      · rw [show wp s = w s from Function.update_of_ne hs _ _]
        exact hw s b
    obtain ⟨lo,up⟩ := share_bounds _ _ (hi u) _ (hw u) (a.b j)
    obtain ⟨bound,wr,gr,ru,sl⟩ := grid_rate T ht _ _ (hg u) (gu u) lo up
    have one : r*(mistake true (y j) + p v) + (1-r)*(mistake false (y j) + p (w u)) ≤
        target j + p (w u) + err j :=
      drift _ _ (hi u) _ (hw u) (a.b j) (y j) _ r _ (hg u) wr gr ru sl
    have old : valPot a i w = p (w u) + other := split_pot a i w u
    have new : valPot a i wp = p v + other := by
      rw [split_pot a i wp u, yes_eq,no_eq]
    rw [List.length_cons]
    apply le_trans (grid_step T js.length c ht bound _
      (mistake true (y j) + p v + rest)
      (mistake false (y j) + p (w u) + rest) ?_)
    · change _ ≤ rs (j::js) target + valPot a i w + rs (j::js) err
      have cons (f : Nat → ℝ) : rs (j::js) f = f j + rs js f := by simp [rs]
      rw [cons,cons,old]
      unfold r at one
      unfold rest
      linarith only [one]
    · intro b _
      have yes : gridAvg T js.length (run T a y js wp) ≤ rs js target + valPot a i wp + rs js err :=
        ih wp hp
      have no : gridAvg T js.length (run T a y js w) ≤ rs js target + valPot a i w + rs js err :=
        ih w hw
      rw [new] at yes
      rw [old] at no
      by_cases h : b < c
      · simp only [run,List.headD_cons,List.tail_cons,show probCut T a w j = c from rfl,
          h,↓reduceIte]
        rw [grid_add T _ ht]
        change mistake true (y j) + gridAvg T js.length (run T a y js wp) ≤ _
        unfold rest
        linarith only [yes]
      · simp only [run,List.headD_cons,List.tail_cons,show probCut T a w j = c from rfl,
          h,↓reduceIte]
        rw [grid_add T _ ht]
        unfold rest
        linarith only [no]

end C12.Dual
