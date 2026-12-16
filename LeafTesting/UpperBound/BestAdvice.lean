import LeafTesting.Marginal.DualFixed
namespace C12.Dual
open Upper C12.Matrix
noncomputable section

private structure ChoiceData where
  F : Finset X
  g : Bool → ℝ
  pos : ∀ u, 0 < g u
  small : ∀ u, g u < 1

private def price (T d : Nat) (xs : List X) (a : ChoiceData) :=
  overhead T d a.F a.g + fee T a.F a.g (pointAt xs)

private theorem near (T d : Nat) (xs : List X) :
    ∃ a, ∀ b, price T d xs a ≤ price T d xs b + 1 := by
  let S := Set.range (price T d xs)
  have ne : S.Nonempty := ⟨_,⟨∅,fun _ ↦ 1/2,by intro; norm_num,by intro; norm_num⟩,rfl⟩
  have low : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    have p := a.pos
    have log (n k : Nat) : 0 ≤ Real.log ((Dim.masks n k).length:ℝ) :=
      Real.log_nonneg (by exact_mod_cast Dim.masks_pos n k)
    apply add_nonneg
    · exact add_nonneg (div_nonneg (log _ _) (p false).le) (div_nonneg (log _ _) (p true).le)
    · unfold fee rs
      apply List.sum_nonneg
      intro y hy
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact add_nonneg (mul_nonneg (by norm_num) (p _).le) (by positivity)
  obtain ⟨_,⟨a,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne (show sInf S < sInf S + 1 by linarith)
  exact ⟨a,fun b ↦ lt.le.trans (add_le_add_left (csInf_le low ⟨b,rfl⟩) _)⟩

def bestAdvice (T d : Nat) (xs : List X) : Advice :=
  let a := Classical.choose (near T d xs)
  advice T d a.F a.g xs

private theorem fee_map (T : Nat) (F : Finset X) (g : Bool → ℝ) (x : Nat → X) :
    fee T F g (pointAt ((List.range T).map x)) = fee T F g x := by
  unfold fee rs
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [pointAt_map T x j hj]

theorem best_bound (T d : Nat) (ht : 0 < T) (hd : Dim.HasDim predict (fun _ => True) d)
    (F : Finset X) (g : Bool → ℝ) (hg : ∀ u, 0 < g u) (gu : ∀ u, g u < 1)
    (x : Nat → X) (h : H) :
    let a := bestAdvice T d ((List.range T).map x)
    gridAvg T T (fun l => Elim.excess (List.range T) (policy T a l) (predict h ∘ x)) ≤
      overhead T d F g + fee T F g x + 1 := by
  dsimp only [bestAdvice]
  let a := Classical.choose (near T d ((List.range T).map x))
  have hl : price T d ((List.range T).map x) a ≤ price T d ((List.range T).map x) ⟨F,g,hg,gu⟩ + 1 :=
    Classical.choose_spec (near T d ((List.range T).map x)) ⟨F,g,hg,gu⟩
  unfold price at hl
  rw [fee_map, fee_map] at hl
  have low := fixed T d ht hd a.F a.g a.pos a.small x h
  dsimp only at low
  apply le_trans low
  exact hl

end
end C12.Dual
