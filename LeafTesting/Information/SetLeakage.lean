import LeafTesting.Information.RandomDecoder
import LeafTesting.Information.ProbeOutput
import LeafTesting.Information.TranscriptFano
namespace C12.Aux
open Protocol Probe
noncomputable section
variable {I : Type} [Fintype I]

def setTest (xs : List ℕ) (n k : ℕ) (r : ℕ → Bool) (s : Fin xs.length → Bool) :=
  decide (k ≤ hits r (decodeSet xs n s))

theorem set_event (r : ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup) (π : Policy) (n k : ℕ) :
    (∑ s, if setTest xs n k r s then channel r .aux xs.length n k
      (compile π xs.length [] xs) (probeSet xs n) s else 0) = chance xs n k π r r := by
  rw [channel_event,← coupled_event r xs nd π n k,← output_win r xs nd π n k .aux]
  simp [setTest,indicator]

theorem set_leak (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) (b : ℝ)
    (cap : ∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs → score p.weight r k u ≤ b) :
    let t := compile π xs.length [] xs
    let K := fun i ↦ channel (r i) .aux xs.length n k t (probeSet xs n)
    let E := fun i ↦ setTest xs n k (r i)
    (∀ i, ∑ s, K i s = 1) ∧
    successMass p K E = success p r xs n k π ∧
    sSup (allGains p K) = expLeak p K ∧
    success p r xs n k π ≤ sSup (allGains p K)*b ∧
    sSup (allGains p K) ≤ 4^k := by
  intro t K E
  have eq : successMass p K E = success p r xs n k π := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (p.weight i * ·) (set_event _ _ nd _ _ _)
  have nn (i s) : 0 ≤ K i s := by unfold K channel; positivity
  have a := (random_operational p K nn).2
  refine ⟨fun _ ↦ channel_norm _ _ _ _ _ _ _,eq,a,?_,?_⟩
  · rw [a,← eq]
    apply leak_event _ _ _ nn
    intro s
    obtain ⟨l,d,h⟩ := decode_legal xs nd n s
    simpa [E,setTest,score,indicator,apply_ite Nat.cast] using cap _ l d h
  · rw [a]
    exact leakage_bound p k K
      (channel (fun _ ↦ false) .ref xs.length n k t (probeSet xs n))
      (channel_norm _ _ _ _ _ _ _) (fun i _ ↦ channel_dom _ _ _ _ t _)

theorem leak_route (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) (b : ℝ)
    (cap : ∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs → score p.weight r k u ≤ b) :
    success p r xs n k π ≤ 4^k*b := by
  have nb : 0 ≤ b := (show 0 ≤ score p.weight r k [] from
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (p.nonneg i) (Nat.cast_nonneg _))).trans
    (cap [] (by simp) (by simp) (by simp))
  obtain ⟨_,_,_,u,v⟩ := set_leak p r xs nd n k π b cap
  exact u.trans (mul_le_mul_of_nonneg_right v nb)
end
end C12.Aux
