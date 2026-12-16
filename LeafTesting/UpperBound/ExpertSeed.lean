import LeafTesting.UpperBound.SeedIntegral
namespace C12.Panels
open Experts MeasureTheory
variable {A I : Type} [Nonempty I]

theorem expert_kernel (b : I → A → Bool) (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1)
    (l : List (A × Bool)) (w : Weights I) (f : List Bool → ℝ) :
    kernel (expertAlg b γ hg hu) l w f = expect γ (rounds b l) w.val f := by
  induction l generalizing w f with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    rw [kernel,ih,ih]
    rfl

theorem expert_seed (b : I → A → Bool) (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1)
    (xs : List A) (w : Weights I) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (t : Ω → Plan), (∀ z, Valid xs.length (t z)) ∧
      ∀ l : List (A × Bool), l.map Prod.fst = xs → ∀ f : List Bool → ℝ,
        Integrable (fun z => f (play (t z) (l.map Prod.snd))) μ ∧
        (∫ z, f (play (t z) (l.map Prod.snd)) ∂μ) = expect γ (rounds b l) w.val f := by
  obtain ⟨Ω,m,μ,p,t,v,q⟩ := sample_integral (expertAlg b γ hg hu) xs w
  exact ⟨Ω,m,μ,p,t,v,fun l e f => ⟨(q l e f).1,(q l e f).2.trans (expert_kernel _ _ _ _ _ _ _)⟩⟩
end C12.Panels
