import LeafTesting.UpperBound.ExpertBound
namespace C12.Experts
open Upper
noncomputable section

/-- A stochastic online decision rule. The skip continuation receives no observation. -/
structure Algorithm (X W : Type) where
  prob : W → X → ℝ
  skip : W → X → W
  probe : W → X → Bool → W
  legal : ∀ w x, 0 ≤ prob w x ∧ prob w x ≤ 1

variable {X W I : Type}

def expected (a : Algorithm X W) : List (X × Bool) → W → ℝ
  | [], _ => 0
  | (x,y)::l,w => a.prob w x * (mistake true y + expected a l (a.probe w x y)) +
      (1-a.prob w x) * (mistake false y + expected a l (a.skip w x))

abbrev Weights (I : Type) := {w : I → ℝ // Good w}
variable [Nonempty I]
def expertAlg (b : I → X → Bool) (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) :
    Algorithm X (Weights I) where
  prob w x := rate γ w.val (fun i => b i x)
  skip w _ := w
  probe w x y := ⟨nextW w.val (fun i => b i x)
    (γ*sign y/rate γ w.val (fun i => b i x)),
    (weights _ w.property (Classical.arbitrary I) _ _).2.2.2.1⟩
  legal w x := by
    obtain ⟨hr,_,h,_⟩ := valid γ hg hu w.val w.property (Classical.arbitrary I) (fun i => b i x)
    exact ⟨hg.le.trans hr,h⟩

def rounds (b : I → X → Bool) (l : List (X × Bool)) :=
  l.map (fun z => ((fun i => b i z.1),z.2))

theorem simulation (b : I → X → Bool) (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1)
    (l : List (X × Bool)) (w : Weights I) :
    expected (expertAlg b γ hg hu) l w = loss γ (rounds b l) w.val := by
  induction l generalizing w with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    rw [expected,ih,ih]
    rfl

theorem individual (b : I → X → Bool) (p : I → ℝ) (hp : Good p) (s : (∑' i, p i) = 1)
    (T : Nat) (ht : 0 < T) :
    ∃ a : Algorithm X (Weights I), ∀ (l : List (X × Bool)), l.length = T → ∀ i,
    expected a l ⟨p,hp⟩ - (l.map (fun z => mistake (b i z.1) z.2)).sum ≤
      (2+Real.log (1/p i))*Real.sqrt T := by
  obtain ⟨a,c,_⟩ := countable_tune T ht _ (hp.1 (Classical.arbitrary I))
  refine ⟨expertAlg b _ a c,?_⟩
  intro l len i
  rw [simulation]
  have h := countable_experts p hp s (rounds b l) i
  have e := expect_total (1/Real.sqrt T) (rounds b l) p 0
  simp only [zero_add] at e
  rw [show (rounds b l).length = T by simp [rounds,len],e] at h
  simpa only [errors,rounds,List.map_map,Function.comp_def] using h

end
end C12.Experts
