import LeafTesting.Information.ChenSpecial
import LeafTesting.Information.FullFeedback
namespace C12.Aux
open Protocol Probe C12.Matrix Sampling
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]

theorem coupled_event (r : Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (π : Policy) (n k : Nat) :
    (law r .aux xs.length n k (compile π xs.length [] xs) (win r n k):ℝ) / 4^xs.length =
      chance xs n k π r r := by
  rw [switch_preserves,← actual_full π r xs.length [] xs nd rfl (fun _ ↦ 0)]
  simp only [chance,rs_cast,noises,noise_total,noise_length,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem path_event_ratio (r : ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (π : Policy) (n k : ℕ) :
    chance xs n k π r r ≤ 4^k * chance xs n k π r (fun _ ↦ false) := by
  rw [← coupled_event r xs nd,← reference_event r xs nd,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ratio_dom r xs.length n k (compile π xs.length [] xs) (win r n k)


def success (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (n k : ℕ) (π : Policy) :=
  ∑ i, p.weight i * chance xs n k π (r i) (r i)

theorem channel_dom {S : Type} [Fintype S] [DecidableEq S] (r : ℕ → Bool)
    (h n k : ℕ) (t : Tree ℕ) (out : History → S) (s : S) :
    channel r .aux h n k t out s ≤
      4^k * channel (fun _ ↦ false) .ref h n k t out s := by
  unfold channel
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ratio_dom r h n k t (fun l ↦ if out l = s then 1 else 0)

def lossOne (r : ℕ → Bool) (n k : ℕ) (l : History) : ℕ :=
  if k ≤ hits r ((probePositions l).take n) then 0 else 1

def test {h : ℕ} {t : Tree ℕ} (r : ℕ → Bool) (n k : ℕ) (s : Alphabet h t) :=
  decide (lossOne r n k (read s) < 1)

theorem transcript_event (r g : ℕ → Bool) (m : Mode) (h n k : ℕ) (t : Tree ℕ) :
    (∑ s, if test (h := h) (t := t) r n k s then channel g m h n k t (encode h t) s else 0) =
    (law g m h n k t (win r n k) : ℝ)/4^h := by
  have e : (fun l ↦ if decide (lossOne r n k l < 1) then (1:ℕ) else 0) = win r n k := by
    funext l
    unfold win lossOne
    split <;> simp
  exact (full_event g m h n k t (fun l ↦ decide (lossOne r n k l < 1))).trans (by rw [e])

theorem zero_hinge {S : Type} [Fintype S] (k : ℕ) (K R : S → ℝ)
    (nn : ∀ s, 0 ≤ K s) (nr : ∀ s, 0 ≤ R s) (dom : ∀ s, K s ≤ 4^k * R s) :
    hockey k K R = 0 := by
  rw [hinge_divergence k K R nn nr]
  apply Finset.sum_eq_zero
  intro s _
  split
  next h => exact le_antisymm (by simpa [h] using dom s) (nn s)
  next h =>
    have le := (div_le_iff₀ (lt_of_le_of_ne (nr s) (Ne.symm h))).mpr (dom s)
    rw [hinge,max_eq_right (sub_nonpos.mpr le),mul_zero]

theorem transcript_fano (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) :
    let t := compile π xs.length [] xs
    let out := encode xs.length t
    let K := fun i ↦ channel (r i) .aux xs.length n k t out
    let R := channel (fun _ ↦ false) .ref xs.length n k t out
    let E := fun i ↦ test (h := xs.length) (t := t) (r i) n k
    let sup := sSup (insert 0 (quantiles p k K E))
    successMass p K E = success p r xs n k π ∧
    successMass p (fun _ ↦ R) E = rho p r xs n k π ∧
    (∀ i, hockey k (K i) R = 0) ∧
    max 0 (1-4^k*rho p r xs n k π) ≤ sup ∧ sup ≤ 1-success p r xs n k π := by
  intro t out K R E sup
  have a : successMass p K E = success p r xs n k π := by
    unfold successMass success
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (p.weight i * ·) ((transcript_event (r i) (r i) .aux _ n k t).trans
      (coupled_event _ xs nd π n k))
  have b : successMass p (fun _ ↦ R) E = rho p r xs n k π := by
    unfold successMass rho
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (p.weight i * ·) ((transcript_event (r i) _ .ref _ n k t).trans
      (reference_event _ xs nd π n k))
  have hz (i) : hockey k (K i) R = 0 :=
    zero_hinge _ _ _ (fun s ↦ by unfold K channel; positivity)
      (fun s ↦ by unfold R channel; positivity) (channel_dom (r i) _ _ _ t out)
  have q := chen_zero p k K R E (fun i ↦ channel_norm _ _ _ _ _ _ _)
    (fun i s ↦ by unfold K channel; positivity) (channel_norm _ _ _ _ _ _ _)
    (fun s ↦ by unfold R channel; positivity) hz
  exact ⟨a,b,hz,by simpa only [a,b] using q⟩

theorem fano_route (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) :
    success p r xs n k π ≤ 4^k*rho p r xs n k π := by
  obtain ⟨_,_,_,a,b⟩ := transcript_fano p r xs nd n k π
  have q := (le_max_right _ _).trans (a.trans b)
  linarith only [q]

end
end C12.Aux
