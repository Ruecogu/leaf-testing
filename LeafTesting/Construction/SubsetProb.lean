import LeafTesting.Probability.FinLaw
namespace C12.Original
open scoped Classical

theorem all_on {A : Type} [Fintype A] (P : Law A) (N : ℕ) (s : Finset (Fin N)) (E : A → Prop) :
    (iid P N).Pr (fun x => ∀ i ∈ s, E (x i)) = (P.Pr E)^s.card := by
  let f := fun (i : Fin N) (a : A) ↦ if i ∈ s then (if E a then (1:ℝ) else 0) else 1
  have e (x : Fin N → A) : (if ∀ i ∈ s, E (x i) then (1:ℝ) else 0) = ∏ i, f i (x i) := by
    split
    · next h =>
      symm
      apply Finset.prod_eq_one
      intro i _
      by_cases m : i ∈ s
      · simp [f,m,h i m]
      · simp [f,m]
    · next h =>
      push Not at h
      obtain ⟨i,m,u⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,m,u])).symm
  have q (i : Fin N) : P.avg (f i) = if i ∈ s then P.Pr E else 1 := by
    by_cases m : i ∈ s <;> simp [f,m,Law.avg,Law.Pr,P.norm]
  refine Eq.trans ?_ ((iid_factor P N f).trans ?_)
  · unfold Law.Pr
    apply congrArg (iid P N).avg
    funext x
    rw [← e x]
    split <;> simp_all
  simp only [q,← Finset.prod_filter]
  simp

theorem subset_prob (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (D n k : ℕ)
    (s : Finset (Fin D)) (hs : s.card ≤ n) :
    (iid (coin p lo hi) D).Pr (fun x => k ≤ (s.filter (fun j => x j = true)).card) ≤
      (n.choose k : ℝ)*p^k := by
  let P := coin p lo hi
  let E := fun b : Bool ↦ b = true
  have prob : P.Pr E = p := by simp [P,E,coin,Law.Pr,Law.avg]
  apply le_trans ((iid P D).union_le (s.powersetCard k)
    (fun t x ↦ ∀ j ∈ t, E (x j)) _ ?_)
  · have eq : (∑ t ∈ s.powersetCard k, (iid P D).Pr (fun x ↦ ∀ j ∈ t, E (x j))) =
        ∑ _t ∈ s.powersetCard k, p^k := by
      refine Finset.sum_congr rfl (fun t ht ↦ ?_)
      rw [all_on P D t E,prob,(Finset.mem_powersetCard.mp ht).2]
    rw [eq,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose k hs)) (pow_nonneg lo _)
  · intro x hx
    obtain ⟨t,ts,tk⟩ := Finset.exists_subset_card_eq hx
    exact ⟨t,Finset.mem_powersetCard.mpr ⟨ts.trans (Finset.filter_subset _ _),tk⟩,
      fun j hj ↦ (Finset.mem_filter.mp (ts hj)).2⟩

end C12.Original
