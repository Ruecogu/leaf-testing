import LeafTesting.Information.LeafSwitch
import LeafTesting.Information.SetLeakage

namespace C12.Aux
open Protocol Probe
noncomputable section
variable {I : Type} [Fintype I]

/-- A cut changes the feedback law, not the threshold tested on the decoded set. -/
theorem leaf_output_win (r : Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (π : Policy) (n k : ℕ) :
    law r .aux xs.length n (k-1) (compile π xs.length [] xs)
      (fun l ↦ indicator r k (decodeSet xs n (probeSet xs n l))) =
    law r .aux xs.length n (k-1) (compile π xs.length [] xs) (win r n k) := by
  apply law_congr_probes _ _ _ _ _ _ _ _ nd
  intro l d s
  simp only [win,indicator,hits,((decode_perm xs nd n l d s).filter r).length_eq]
  rfl

theorem leaf_set_event (r : ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup) (π : Policy) (n k : ℕ) :
    (∑ s, if setTest xs n k r s then channel r .aux xs.length n (k-1)
      (compile π xs.length [] xs) (probeSet xs n) s else 0) = chance xs n k π r r := by
  rw [channel_event,← leaf_coupled_event r xs nd π n k,← leaf_output_win r xs nd π n k]
  simp [setTest,indicator]

theorem leaf_set_leak (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) (b : ℝ)
    (cap : ∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs → score p.weight r k u ≤ b) :
    let t := compile π xs.length [] xs
    let K := fun i ↦ channel (r i) .aux xs.length n (k-1) t (probeSet xs n)
    let E := fun i ↦ setTest xs n k (r i)
    (∀ i, ∑ s, K i s = 1) ∧
    successMass p K E = success p r xs n k π ∧
    sSup (allGains p K) = expLeak p K ∧
    success p r xs n k π ≤ sSup (allGains p K)*b ∧
    sSup (allGains p K) ≤ 4^(k-1) := by
  intro t K E
  have eq : successMass p K E = success p r xs n k π := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (p.weight i * ·) (leaf_set_event _ _ nd _ _ _)
  have nn (i s) : 0 ≤ K i s := by unfold K channel; positivity
  have a := (random_operational p K nn).2
  refine ⟨fun _ ↦ channel_norm _ _ _ _ _ _ _,eq,a,?_,?_⟩
  · rw [a,← eq]
    apply leak_event _ _ _ nn
    intro s
    obtain ⟨l,d,h⟩ := decode_legal xs nd n s
    simpa [E,setTest,score,indicator,apply_ite Nat.cast] using cap _ l d h
  · rw [a]
    exact leakage_bound p (k-1) K
      (channel (fun _ ↦ false) .ref xs.length n (k-1) t (probeSet xs n))
      (channel_norm _ _ _ _ _ _ _) (fun i _ ↦ channel_dom _ _ _ _ t _)

theorem leaf_leak_route (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) (b : ℝ)
    (cap : ∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs → score p.weight r k u ≤ b) :
    success p r xs n k π ≤ 4^(k-1)*b := by
  have nb : 0 ≤ b := (show 0 ≤ score p.weight r k [] from
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (p.nonneg i) (Nat.cast_nonneg _))).trans
    (cap [] (by simp) (by simp) (by simp))
  obtain ⟨_,_,_,u,v⟩ := leaf_set_leak p r xs nd n k π b cap
  exact u.trans (mul_le_mul_of_nonneg_right v nb)

end
end C12.Aux
