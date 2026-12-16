import LeafTesting.UpperBound.OnlineRun
import LeafTesting.UpperBound.GridAverage
import LeafTesting.UpperBound.GridRate
import LeafTesting.UpperBound.Drift
noncomputable section
namespace C12.Upper
open C12.Matrix Sampling

theorem path_bound (T : Nat) (ht : 0 < T) (M : List Mask) (i : Mask) (hi : i ∈ M)
    (γ : ℝ) (hg : 0 < γ) (gu : γ < 1) (b : Nat → Tips) (y : Nat → Bool)
    (js : List Nat) (w : Wts) (hw : ∀ j, 0 < w j) :
    gridAvg T js.length (path T M γ b y js w) ≤
      rs js (fun j ↦ mistake (b j i) (y j)) + pot M i w / γ + js.length*(2*γ+1/(T:ℝ)) := by
  induction js generalizing w with
  | nil =>
    simpa [gridAvg,draws,rs,path] using div_nonneg (pot_nonneg M i hi w hw) hg.le
  | cons j js ih =>
    let c := cut T γ (share M w (b j))
    let r := (c:ℝ)/T
    let wp := bump T M γ w (b j) (y j)
    let rest := rs js (fun a ↦ mistake (b a i) (y a)) + js.length*(2*γ+1/(T:ℝ))
    have hp (a : Mask) : 0 < wp a := mul_pos (hw a) (Real.exp_pos _)
    obtain ⟨a,d⟩ := share_bounds M i hi w hw (b j)
    obtain ⟨bound,wr,gr,ru,sl⟩ := grid_rate T ht γ _ hg gu a d
    have one : r*(mistake true (y j) + pot M i wp/γ) +
        (1-r)*(mistake false (y j) + pot M i w/γ) ≤
        mistake (b j i) (y j) + pot M i w/γ + (2*γ+1/(T:ℝ)) :=
      drift M i hi w hw (b j) (y j) γ r _ hg wr gr ru sl
    rw [List.length_cons]
    apply le_trans (grid_step T js.length c ht bound _
      (mistake true (y j) + pot M i wp/γ + rest)
      (mistake false (y j) + pot M i w/γ + rest) ?_)
    · have eq : rs (j::js) (fun a ↦ mistake (b a i) (y a)) =
          mistake (b j i) (y j) + rs js (fun a ↦ mistake (b a i) (y a)) := by simp [rs]
      rw [eq,Nat.cast_add,Nat.cast_one]
      unfold r at one
      unfold rest
      linarith only [one]
    · intro u _
      have yes := ih wp hp
      have no := ih w hw
      by_cases h : u < c
      · simp only [path,List.headD_cons,List.tail_cons,show cut T γ (share M w (b j)) = c from rfl,
          h,↓reduceIte]
        rw [grid_add T _ ht]
        change mistake true (y j) + gridAvg T js.length (path T M γ b y js wp) ≤ _
        unfold rest
        linarith only [yes]
      · simp only [path,List.headD_cons,List.tail_cons,show cut T γ (share M w (b j)) = c from rfl,
          h,↓reduceIte]
        rw [grid_add T _ ht]
        unfold rest
        linarith only [no]
end C12.Upper
