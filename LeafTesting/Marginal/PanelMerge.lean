import LeafTesting.Marginal.HeadDraw
import LeafTesting.Marginal.TailDraw
import LeafTesting.Marginal.MergePlans
import LeafTesting.Marginal.PanelGame
namespace C12.Panels
open C12.Matrix Original
noncomputable section

def joined (F : Finset X) (xs : List X) (L R : Draw) : Draw :=
  ⟨L.A × R.A,inferInstance,L.law.pair R.law,fun z => merge F xs (L.tree z.1) (R.tree z.2)⟩

def riskCost (D : Draw) (l : List (X × Bool)) :=
  eval D (l.map Prod.snd) (cost (l.map Prod.snd))

theorem join_eval (F : Finset X) (l : List (X × Bool)) (L R : Draw)
    (hl : Full (inPart F l).length L) (hr : Full (outPart F l).length R) :
    let D := joined F (l.map Prod.fst) L R
    (∀ z, (play (D.tree z) (l.map Prod.snd)).length = l.length) ∧
    riskCost D l = riskCost L (inPart F l) + riskCost R (outPart F l) := by
  intro D
  have e (z : L.A × R.A) := merge_cost F l _ _ (hl z.1) (hr z.2)
  refine ⟨fun z => (e z).1,?_⟩
  let f := fun z => cost ((inPart F l).map Prod.snd) (play (L.tree z) ((inPart F l).map Prod.snd))
  let g := fun z => cost ((outPart F l).map Prod.snd) (play (R.tree z) ((outPart F l).map Prod.snd))
  refine Eq.trans (b := (L.law.pair R.law).avg (fun z => f z.1 + g z.2)) ?_ ?_
  · exact congrArg (L.law.pair R.law).avg (funext fun z => (e z).2)
  · exact (show (L.law.pair R.law).avg (fun z => f z.1 + g z.2) =
        (L.law.pair R.law).avg (fun z => f z.1) + (L.law.pair R.law).avg (fun z => g z.2)
      by simp [Law.avg,mul_add,Finset.sum_add_distrib]).trans
      (congrArg₂ (· + ·) (L.law.pair_left R.law f) (L.law.pair_right R.law g))

theorem part_maps (F : Finset X) (l : List (X × Bool)) :
    (inPart F l).map Prod.fst = (l.map Prod.fst).filter (fun x => decide (x ∈ F)) ∧
    (outPart F l).map Prod.fst = (l.map Prod.fst).filter (fun x => decide (x ∉ F)) := by
  induction l with
  | nil => simp [inPart,outPart]
  | cons z l ih => by_cases h : z.1 ∈ F <;> simp [inPart,outPart,h] at ih ⊢ <;> exact ih

theorem grouped (xs : List X) (F : Finset X) (d : ℕ)
    (hd : Dim.HasDim predict (fun _ => True) d) (dp : 1 ≤ d) :
    ∃ D : Draw, ∀ l : List (X × Bool), l.map Prod.fst = xs →
      (∀ z, (play (D.tree z) (l.map Prod.snd)).length = l.length) ∧
      ∀ h : H, riskCost D l - err h l ≤
        Real.sqrt (8*(inPart F l).length*(F.card:ℝ)*Real.log 2) +
        Real.sqrt (8*(outPart F l).length*(d:ℝ)*Real.log (Real.exp 1*(outPart F l).length)) := by
  obtain ⟨L,hl,bl⟩ := head_draw (xs.filter (fun x => decide (x ∈ F))) F
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  obtain ⟨R,hr,br⟩ := tail_draw (xs.filter (fun x => decide (x ∉ F))) d hd dp
  refine ⟨joined F xs L R,?_⟩
  intro l e
  subst xs
  obtain ⟨a,b⟩ := part_maps F l
  have la := congrArg List.length a
  have lb := congrArg List.length b
  simp only [List.length_map] at la lb
  rw [← la] at hl
  rw [← lb] at hr
  obtain ⟨len,q⟩ := join_eval F l L R hl hr
  refine ⟨len,fun h => ?_⟩
  rw [q,← split_err F l h,add_sub_add_comm,la,lb]
  exact add_le_add (bl _ a h) (br _ b h)
end
end C12.Panels
