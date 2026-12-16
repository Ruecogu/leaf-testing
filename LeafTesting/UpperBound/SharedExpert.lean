import LeafTesting.UpperBound.SharedSeed
namespace C12.Shared
open Experts Upper Panels MeasureTheory
variable {X W I : Type} [Nonempty I]
noncomputable section

/-- A pure plan compiled with the same coin, for comparison with the list protocol. -/
def tree (a : Algorithm X W) (z : ℝ) : List X → W → ℝ → ℝ → Plan
  | [], _, _, _ => .done
  | x::xs,w,u,v =>
    let c := u + (v-u)*a.prob w x
    if z ≤ c then .ask (tree a z xs (a.probe w x false) u c)
      (tree a z xs (a.probe w x true) u c)
    else .skip (tree a z xs (a.skip w x) c v)

theorem realize (a : Algorithm X W) (z : ℝ) (l : List (X × Bool)) (w : W) (u v : ℝ) :
    play (tree a z (l.map Prod.fst) w u v) (l.map Prod.snd) = run a z l w u v := by
  induction l generalizing w u v with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    cases y <;> simp only [List.map_cons,tree,run] <;> split <;> simp [play,ih]

theorem expert (b : I → X → Bool) (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1)
    (l : List (X × Bool)) (w : Weights I) (f : List Bool → ℝ) :
    (∫ z, f (run (expertAlg b γ hg hu) z l w 0 1) ∂coin) = expect γ (rounds b l) w.val f :=
  (shared _ l w f).2.trans (expert_kernel _ _ _ _ _ _ _)

theorem individual_online (b : I → X → Bool) (p : I → ℝ) (hp : Good p)
    (s : (∑' i, p i) = 1) (T : ℕ) (ht : 0 < T) :
    ∃ a : Algorithm X (Weights I), ∀ l : List (X × Bool), l.length = T →
      let L := fun z ↦ cost (l.map Prod.snd) (run a z l ⟨p,hp⟩ 0 1)
      Integrable L coin ∧ (∫ z, L z ∂coin) = expected a l ⟨p,hp⟩ ∧
      ∀ i : I, let B := (l.map (fun z ↦ mistake (b i z.1) z.2)).sum
      Integrable (fun z ↦ L z - B) coin ∧
        (∫ z, L z - B ∂coin) ≤ (2+Real.log (1/p i))*Real.sqrt T := by
  obtain ⟨a,h⟩ := individual b p hp s T ht
  refine ⟨a,?_⟩
  intro l hl L
  obtain ⟨hi,eq⟩ := shared a l ⟨p,hp⟩ (cost (l.map Prod.snd))
  have e : (∫ z, L z ∂coin) = expected a l ⟨p,hp⟩ :=
    eq.trans (by simpa using kernel_cost a l ⟨p,hp⟩ 0)
  refine ⟨hi,e,?_⟩
  intro i B
  refine ⟨hi.sub (integrable_const B),?_⟩
  rw [integral_sub hi (integrable_const B),e,integral_const,probReal_univ,one_smul]
  exact h l hl i
end
end C12.Shared
