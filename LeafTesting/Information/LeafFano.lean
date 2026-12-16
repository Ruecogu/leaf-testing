import LeafTesting.Information.LeafSwitch
import LeafTesting.Information.InformationRoutes

namespace C12.Aux
open Protocol Probe
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]

/-- The law reads at most k-1 marked labels from the true row. The event still
tests k marked probes, including the final probe whose feedback is now noise. -/
theorem leaf_transcript_event (r g : ℕ → Bool) (m : Mode) (h n k : ℕ) (t : Tree ℕ) :
    (∑ s, if test (h := h) (t := t) r n k s then
      channel g m h n (k-1) t (encode h t) s else 0) =
    (law g m h n (k-1) t (win r n k) : ℝ)/4^h := by
  have e : (fun l ↦ if decide (lossOne r n k l < 1) then (1:ℕ) else 0) = win r n k := by
    funext l
    unfold win lossOne
    split <;> simp
  exact (full_event g m h n (k-1) t (fun l ↦ decide (lossOne r n k l < 1))).trans (by rw [e])

theorem leaf_transcript_fano (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) :
    let t := compile π xs.length [] xs
    let out := encode xs.length t
    let K := fun i ↦ channel (r i) .aux xs.length n (k-1) t out
    let R := channel (fun _ ↦ false) .ref xs.length n (k-1) t out
    let E := fun i ↦ test (h := xs.length) (t := t) (r i) n k
    let sup := sSup (insert 0 (quantiles p (k-1) K E))
    successMass p K E = success p r xs n k π ∧
    successMass p (fun _ ↦ R) E = rho p r xs n k π ∧
    (∀ i, hockey (k-1) (K i) R = 0) ∧
    max 0 (1-4^(k-1)*rho p r xs n k π) ≤ sup ∧ sup ≤ 1-success p r xs n k π := by
  intro t out K R E sup
  have a : successMass p K E = success p r xs n k π := by
    unfold successMass success
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (p.weight i * ·) ((leaf_transcript_event (r i) (r i) .aux _ n k t).trans
      (leaf_coupled_event _ xs nd π n k))
  have b : successMass p (fun _ ↦ R) E = rho p r xs n k π := by
    unfold successMass rho
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (p.weight i * ·)
    refine (leaf_transcript_event (r i) (fun _ ↦ false) .ref _ n k t).trans ?_
    rw [ref_same (fun _ ↦ false) _ _ k (k-1)]
    exact reference_event _ xs nd π n k
  have hz (i) : hockey (k-1) (K i) R = 0 :=
    zero_hinge _ _ _ (fun s ↦ by unfold K channel; positivity)
      (fun s ↦ by unfold R channel; positivity) (channel_dom (r i) _ _ _ t out)
  have q := chen_zero p (k-1) K R E (fun i ↦ channel_norm _ _ _ _ _ _ _)
    (fun i s ↦ by unfold K channel; positivity) (channel_norm _ _ _ _ _ _ _)
    (fun s ↦ by unfold R channel; positivity) hz
  exact ⟨a,b,hz,by simpa only [a,b] using q⟩

theorem leaf_fano_route (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) :
    success p r xs n k π ≤ 4^(k-1)*rho p r xs n k π := by
  obtain ⟨_,_,_,a,b⟩ := leaf_transcript_fano p r xs nd n k π
  have q := (le_max_right _ _).trans (a.trans b)
  linarith only [q]

theorem leaf_fano_edges (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) :
    let a := success p r xs n k π
    let b := rho p r xs n k π
    (b = 0 → a = 0) ∧ (1 ≤ 4^(k-1)*b → 1-4^(k-1)*b ≤ 0 ∧ 0 ≤ 1-a) := by
  intro a b
  constructor
  · intro hb
    have h : a ≤ 4^(k-1)*b := leaf_fano_route p r xs nd n k π
    rw [hb,mul_zero] at h
    apply le_antisymm h
    unfold a success
    apply Finset.sum_nonneg
    intro i _
    rw [← leaf_coupled_event (r i) xs nd π n k]
    exact mul_nonneg (p.nonneg i) (by positivity)
  · intro sat
    refine ⟨sub_nonpos.mpr sat,?_⟩
    obtain ⟨_,_,_,l,u⟩ := leaf_transcript_fano p r xs nd n k π
    exact (le_max_left _ _).trans (l.trans u)

end
end C12.Aux
