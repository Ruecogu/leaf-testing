import LeafTesting.Protocol.Orders
import LeafTesting.Dimension.VCBridge
import LeafTesting.Bandit.BanditLower
namespace C12.Side
open C12.Matrix Dim Filter

theorem bayes (h a : Bool) :
    let p : ℝ := if h then 1 else 1/4
    let loss := fun b : Bool => if b then 1-p else p
    loss h ≤ 1/4 ∧ loss h ≤ loss a := by
  cases h <;> cases a <;> norm_num

/-- Conditional on the cited full-feedback square-root rate for this class. -/
theorem feedback_factor (full : Nat → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ T : Nat in atTop, c * Real.sqrt T ≤ full T ∧ full T ≤ C * Real.sqrt T) :
    ∀ᶠ T : Nat in atTop,
      (127/16384/C)*Real.sqrt (Real.log T) * full T ≤ Regret.value .online T ∧
      Regret.value .online T ≤ (15/c)*Real.sqrt (Real.log T) * full T := by
  filter_upwards [h,regret_orders] with T b u
  obtain ⟨l,r⟩ := u .online
  unfold Marginal.scale at l r
  rw [Real.sqrt_mul (by positivity)] at l r
  constructor
  · apply le_trans _ l
    apply le_trans (mul_le_mul_of_nonneg_left b.2 (by positivity))
    exact le_of_eq (by field_simp)
  · apply le_trans r
    apply le_trans _ (mul_le_mul_of_nonneg_left b.1 (by positivity))
    exact le_of_eq (by field_simp)

/-- Candidate masses on disjoint points sum to at most one. -/
theorem blocks (m K : Nat) (hm : 0 < m) (ε T : ℝ) (he : 0 ≤ ε) (ht : 0 ≤ T)
    (budget : (∑ _ : Fin m, ∑ _ : Fin K, ε/m) ≤ 1) :
    K*ε ≤ 1 ∧ min (ε*T) ((K:ℝ)*m) ≤ Real.sqrt (m*T) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at budget
  have h : (K:ℝ)*ε ≤ 1 := by
    rwa [show (m:ℝ)*((K:ℝ)*(ε/m)) = K*ε by field_simp] at budget
  exact ⟨h,certificate _ _ _ _ he (by positivity) mp.le ht h⟩

/-- The explicit family allowing zero or one exception in each block. -/
theorem one_per_block (m K : Nat) (k : Fin K) :
    let b := fun (h : Fin m → Option (Fin K)) (x : Fin m × Fin K) =>
      decide (h x.1 = some x.2)
    Shat b m (fun _ => True) := by
  intro b
  let xs := (List.finRange m).map (fun i => (i,k))
  have sh : VCShat b (fun _ => True) xs := by
    refine ⟨List.Nodup.map (fun _ _ e => congrArg Prod.fst e) (List.nodup_finRange m),?_⟩
    intro y
    refine ⟨fun j => if y (j,k) then some k else none,trivial,?_⟩
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    cases e : y (j,k) <;> simp [b,e]
  simpa [xs] using vc_tree _ _ _ sh
end C12.Side
