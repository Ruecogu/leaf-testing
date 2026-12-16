import LeafTesting.UpperBound.Experts
namespace C12.Experts

theorem positive_prior (I : Type) [Countable I] [Nonempty I] :
    ∃ p : I → ℝ, Good p ∧ (∑' i, p i) = 1 := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let w := fun i ↦ (1/2:ℝ)^(f i)
  have pos (i : I) : 0 < w i := by unfold w; positivity
  have sm : Summable w := hasSum_geometric_two.summable.comp_injective hf
  have tot : 0 < ∑' i, w i :=
    sm.tsum_pos (fun i ↦ (pos i).le) (Classical.arbitrary I) (pos _)
  refine ⟨fun i ↦ w i / ∑' j, w j,
    ⟨fun i ↦ div_pos (pos i) tot, sm.div_const _⟩, ?_⟩
  rw [tsum_div_const, div_self tot.ne']

theorem uniform_prior (I : Type) [Fintype I] [Nonempty I] :
    Good (fun _ : I ↦ 1 / (Fintype.card I : ℝ)) ∧
      (∑' _i : I, 1 / (Fintype.card I : ℝ)) = 1 := by
  have p : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨fun _ ↦ by positivity, (hasSum_fintype _).summable⟩, ?_⟩
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ p.ne']

end C12.Experts
