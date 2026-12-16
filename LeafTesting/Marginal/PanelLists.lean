import LeafTesting.UpperBound.OnlineExperts
import LeafTesting.Marginal.CutoffBound

namespace C12.Panels
open C12.Matrix Upper Marginal
open scoped Classical
noncomputable section

def inPart (F : Finset X) (l : List (X × Bool)) :=
  l.filter (fun z ↦ decide (z.1 ∈ F))

def outPart (F : Finset X) (l : List (X × Bool)) :=
  l.filter (fun z ↦ decide (z.1 ∉ F))

def err (h : H) (l : List (X × Bool)) :=
  (l.map (fun z ↦ mistake (predict h z.1) z.2)).sum

theorem split_err (F : Finset X) (l : List (X × Bool)) (h : H) :
    err h (inPart F l) + err h (outPart F l) = err h l := by
  induction l with
  | nil => simp [err,inPart,outPart]
  | cons z l ih =>
    by_cases hz : z.1 ∈ F <;> simp [err,inPart,outPart,hz] at ih ⊢ <;> rw [← ih] <;> ring

theorem in_len (F : Finset X) (l : List (X × Bool)) :
    (inPart F l).length ≤ l.length := List.length_filter_le _ _

theorem out_len (F : Finset X) (l : List (X × Bool)) :
    (outPart F l).length ≤ l.length := List.length_filter_le _ _

theorem in_mem (F : Finset X) (l : List (X × Bool)) :
    ∀ x ∈ (inPart F l).map Prod.fst, x ∈ F := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true (List.mem_filter.mp hz).2

private theorem out_sum (F : Finset X) (l : List (X × Bool)) :
    ((outPart F l).length:ℝ) =
      ((l.map Prod.fst).map (fun x ↦ if x ∈ F then (0:ℝ) else 1)).sum := by
  induction l with
  | nil => simp [outPart]
  | cons z l ih =>
    by_cases hz : z.1 ∈ F <;> simp [outPart,hz,add_comm] at ih ⊢ <;> exact ih

theorem out_count (T : ℕ) (F : Finset X) (s : Fin T → X) (l : List (X × Bool))
    (hl : l.map Prod.fst = List.ofFn s) :
    ((outPart F l).length:ℝ) = outsideCount T F s := by
  rw [out_sum,hl,List.map_ofFn,List.sum_ofFn]
  rfl

end
end C12.Panels
