import LeafTesting.Marginal.PlanLength
import LeafTesting.Marginal.PanelLists
import LeafTesting.Marginal.PanelIndex
import LeafTesting.Marginal.TailPanel
import LeafTesting.Marginal.TunedPanel

namespace C12.Panels
open C12.Matrix

theorem tail_draw (xs : List X) (d : ℕ) (hd : Dim.HasDim predict (fun _ => True) d)
    (dp : 1 ≤ d) :
    ∃ D : Draw, Full xs.length D ∧ ∀ l : List (X × Bool), l.map Prod.fst = xs →
      ∀ h : H, eval D (l.map Prod.snd) (cost (l.map Prod.snd)) - err h l ≤
        Real.sqrt (8*xs.length*(d:ℝ)*Real.log (Real.exp 1*xs.length)) := by
  by_cases ht : xs.length = 0
  · refine ⟨emptyDraw,ht.symm ▸ full_empty,?_⟩
    intro l hl h
    have le : l.length = 0 := by simpa [← hl] using ht
    simp [List.length_eq_zero_iff.mp le,ht,eval,cost,err,Original.Law.avg]
  have pos := Nat.pos_of_ne_zero ht
  obtain ⟨N,b,hn,hu,hlog,cover⟩ := tail_panel xs d hd dp pos
  obtain ⟨a,w,good⟩ := tuned_panel N xs.length b pos hn hu
  refine ⟨sample a (List.range xs.length) w,by simpa using full_sample a (List.range xs.length) w,?_⟩
  intro l hl h
  obtain ⟨i,hb⟩ := cover h
  have len : l.length = xs.length := by rw [← hl,List.length_map]
  have size : (indexed l).length = xs.length := by simp [indexed,len]
  have match_err := index_error l (b i) h (by
    intro j hj
    rw [hb j (by omega)]
    subst xs
    simp)
  have eq := sample_cost a (indexed l) w
  rw [index_map,index_labels,len] at eq
  have q := good (indexed l) size i
  rw [match_err] at q
  rw [eq]
  refine q.trans (Real.sqrt_le_sqrt ?_)
  rw [mul_assoc (8*(xs.length:ℝ))]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

end C12.Panels
