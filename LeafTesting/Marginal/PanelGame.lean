import LeafTesting.Marginal.PanelLists
import LeafTesting.Protocol.Regret
namespace C12.Panels
open C12.Matrix Empirical

variable {T : ℕ} (s : Fin T → X) (y : Fin T → Bool)

def labels := List.ofFn (fun j => (s j,y j))

theorem labels_x : (labels s y).map Prod.fst = List.ofFn s := by
  rw [labels,List.map_ofFn]
  rfl

theorem labels_y : (labels s y).map Prod.snd = List.ofFn y := by
  rw [labels,List.map_ofFn]
  rfl

theorem labels_cost (h : H) :
    err h (labels s y) = ∑ j, Upper.mistake (predict h (s j)) (y j) := by
  rw [err,labels,List.map_ofFn,List.sum_ofFn]
  rfl

theorem range_map {A : Type} (T : ℕ) (x : ℕ → A) :
    (List.range T).map x = List.ofFn (fun j : Fin T => x j) := by
  apply List.ext_getElem
  · simp
  intro j hj hk
  simp

theorem game_cost (T : ℕ) (x : ℕ → X) (y : ℕ → Bool) (h : H) :
    err h (labels (fun j : Fin T => x j) (fun j => y j)) =
      (errors (List.range T) (predict h ∘ x) y : ℝ) := by
  rw [labels_cost,errors,range_map,List.sum_ofFn,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Upper.mistake]

end C12.Panels
