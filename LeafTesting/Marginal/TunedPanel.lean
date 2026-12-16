import LeafTesting.UpperBound.OnlineExperts
namespace C12.Panels
open Experts Upper

theorem tuned_panel {A : Type} (N T : ℕ) (b : Fin N → A → Bool) (ht : 0 < T)
    (hn : 2 ≤ N) (hu : N ≤ 2^T) :
    ∃ (a : Algorithm A (Weights (Fin N))) (w : Weights (Fin N)),
      ∀ (l : List (A × Bool)), l.length = T → ∀ i,
        expected a l w - (l.map (fun z => mistake (b i z.1) z.2)).sum ≤
          Real.sqrt (8*T*Real.log N) := by
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨gp,gu,_⟩ := exact_tune T N ht hn hu
  refine ⟨expertAlg b _ gp gu, ⟨_,(uniform_prior (Fin N)).1⟩,?_⟩
  intro l len i
  rw [simulation]
  have eq : (rounds b l).length = T := by simp [rounds,len]
  have h := finite_experts (rounds b l) i (by rwa [eq]) (by simpa using hn)
    (by simpa [eq] using hu)
  have e := expect_total (Real.sqrt (Real.log N / (2*T))) (rounds b l)
    (fun _ => 1/(N:ℝ)) 0
  simp only [zero_add] at e
  simp only [eq,Fintype.card_fin,e] at h
  simpa only [Fintype.card_fin,errors,rounds,List.map_map,Function.comp_def] using h

theorem singleton_panel {A : Type} (b : Fin 1 → A → Bool) :
    ∃ (a : Algorithm A (Weights (Fin 1))) (w : Weights (Fin 1)),
      ∀ (l : List (A × Bool)) (i : Fin 1),
        expected a l w - (l.map (fun z => mistake (b i z.1) z.2)).sum = 0 := by
  let a : Algorithm A (Weights (Fin 1)) :=
    { prob := fun _ x => digit (b 0 x)
      skip := fun w _ => w
      probe := fun w _ _ => w
      legal := by intro w x; cases b 0 x <;> simp [digit] }
  refine ⟨a,⟨_,(uniform_prior (Fin 1)).1⟩,?_⟩
  intro l i
  rw [Subsingleton.elim i 0,sub_eq_zero]
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨x,y⟩
    rw [expected]
    cases h : b 0 x <;> simp [a,digit,h] at ih ⊢ <;> exact ih

end C12.Panels
