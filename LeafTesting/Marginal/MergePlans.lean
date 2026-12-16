import LeafTesting.Marginal.PlanLength
import LeafTesting.Marginal.PanelLists

namespace C12.Panels
open C12.Matrix

def merge (F : Finset X) : List X → Plan → Plan → Plan
  | [], _, _ => .done
  | x::xs, L, R =>
    if x ∈ F then
      match L with
      | .done => .done
      | .skip t => .skip (merge F xs t R)
      | .ask z o => .ask (merge F xs z R) (merge F xs o R)
    else
      match R with
      | .done => .done
      | .skip t => .skip (merge F xs L t)
      | .ask z o => .ask (merge F xs L z) (merge F xs L o)

private theorem not_done {n : ℕ} (h : Valid (n+1) .done) : False := by
  have q := h (false :: List.replicate n false) (by simp)
  simp [play] at q

private theorem valid_skip {n : ℕ} {t : Plan} (h : Valid (n+1) (.skip t)) : Valid n t := by
  intro ys hy
  exact Nat.succ.inj (h (false::ys) (by simp [hy]))

private theorem valid_ask {n : ℕ} {z o : Plan} (h : Valid (n+1) (.ask z o)) (y : Bool) :
    Valid n (if y then o else z) := by
  intro ys hy
  exact Nat.succ.inj (h (y::ys) (by simp [hy]))

theorem merge_cost (F : Finset X) (l : List (X × Bool)) (L R : Plan)
    (hl : Valid (inPart F l).length L) (hr : Valid (outPart F l).length R) :
    let ys := l.map Prod.snd
    let a := (inPart F l).map Prod.snd
    let b := (outPart F l).map Prod.snd
    (play (merge F (l.map Prod.fst) L R) ys).length = l.length ∧
    cost ys (play (merge F (l.map Prod.fst) L R) ys) = cost a (play L a) + cost b (play R b) := by
  induction l generalizing L R with
  | nil => simp [inPart,outPart,play,cost]
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    by_cases hx : x ∈ F
    · have a : inPart F ((x,y)::l) = (x,y)::inPart F l := by simp [inPart,hx]
      have b : outPart F ((x,y)::l) = outPart F l := by simp [outPart,hx]
      rw [a,List.length_cons] at hl
      rw [b] at hr
      cases L with
      | done => exact (not_done hl).elim
      | skip t =>
        obtain ⟨u,v⟩ := ih t R (valid_skip hl) hr
        simp [a,b,merge,hx,play,cost,u,v,add_assoc]
      | ask z o =>
        obtain ⟨u,v⟩ := ih _ R (valid_ask hl y) hr
        cases y <;> simp [a,b,merge,hx,play,cost,add_assoc] at u v ⊢ <;> exact ⟨u,v⟩
    · have a : inPart F ((x,y)::l) = inPart F l := by simp [inPart,hx]
      have b : outPart F ((x,y)::l) = (x,y)::outPart F l := by simp [outPart,hx]
      rw [a] at hl
      rw [b,List.length_cons] at hr
      cases R with
      | done => exact (not_done hr).elim
      | skip t =>
        obtain ⟨u,v⟩ := ih L t hl (valid_skip hr)
        simp [a,b,merge,hx,play,cost,u,v,add_left_comm]
      | ask z o =>
        obtain ⟨u,v⟩ := ih L _ hl (valid_ask hr y)
        cases y <;> simp [a,b,merge,hx,play,cost,add_left_comm] at u v ⊢ <;> exact ⟨u,v⟩

end C12.Panels
