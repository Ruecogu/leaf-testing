import LeafTesting.Marginal.PlanLength
import LeafTesting.Marginal.PanelLists
import LeafTesting.Marginal.HeadPanel
import LeafTesting.Marginal.TunedPanel

namespace C12.Panels
open C12.Matrix

theorem head_draw (xs : List X) (F : Finset X) (hF : ∀ x ∈ xs, x ∈ F) :
    ∃ D : Draw, Full xs.length D ∧ ∀ l : List (X × Bool), l.map Prod.fst = xs → ∀ h : H,
      eval D (l.map Prod.snd) (cost (l.map Prod.snd)) - err h l ≤
        Real.sqrt (8*xs.length*(F.card:ℝ)*Real.log 2) := by
  by_cases ht : xs = []
  · subst xs
    refine ⟨emptyDraw,full_empty,?_⟩
    intro l hl h
    have : l = [] := by simpa using hl
    subst l
    simp [eval,Original.Law.avg,cost,err]
  obtain ⟨N,b,hn,hu,lg,cover⟩ := head_panel xs F hF (List.length_pos_of_ne_nil ht)
  obtain ⟨a,w,bound⟩ := tuned_panel N xs.length b (List.length_pos_of_ne_nil ht) hn hu
  refine ⟨sample a xs w,full_sample a xs w,?_⟩
  intro l hl h
  obtain ⟨i,eq⟩ := cover h
  have len : l.length = xs.length := by rw [← hl,List.length_map]
  have cost_eq : err h l = (l.map (fun z ↦ Upper.mistake (b i z.1) z.2)).sum := by
    unfold err
    congr 1
    apply List.map_congr_left
    intro z hz
    have mem : z.1 ∈ xs := hl ▸ List.mem_map_of_mem (f := Prod.fst) hz
    rw [eq z.1 mem]
  have e := sample_cost a l w
  rw [hl] at e
  rw [e,cost_eq]
  apply (bound l len i).trans
  apply Real.sqrt_le_sqrt
  rw [mul_assoc (8*(xs.length:ℝ))]
  exact mul_le_mul_of_nonneg_left lg (by positivity)

end C12.Panels
