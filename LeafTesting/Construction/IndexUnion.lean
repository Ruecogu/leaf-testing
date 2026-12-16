import LeafTesting.Probability.MeasureTail
namespace C12.Marginal
open C12.Matrix MeasureTheory
theorem index_union {A : Type} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P]
    (N : ℕ) (E : ℕ → Set A) (r : ℝ) (one : ∀ i ∈ rows N, P.real (E i) ≤ r) :
    P.real {x | ∃ i ∈ rows N, x ∈ E i} ≤ (N:ℝ)^5 * r := by
  let F := fun i : Fin (N^5) => E (i.val+1)
  have sub : {x | ∃ i ∈ rows N, x ∈ E i} ⊆ ⋃ i, F i := by
    rintro s ⟨i,hi,e⟩
    obtain ⟨a,b⟩ := (mem_indices _ _).mp hi
    refine Set.mem_iUnion.mpr ⟨⟨i-1,by omega⟩,?_⟩
    simpa only [F,Nat.sub_add_cancel a] using e
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le F).trans ?_)
  have h (i : Fin (N^5)) : P.real (F i) ≤ r :=
    one (i.val+1) ((mem_indices _ _).mpr ⟨by omega,by omega⟩)
  simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => P.real (F i)) r (fun i _ => h i)
end C12.Marginal
