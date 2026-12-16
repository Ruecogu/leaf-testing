import LeafTesting.Information.AuxEvent
import LeafTesting.Information.AuxDensity
import LeafTesting.Information.AuxChannel
namespace C12.Aux
open Probe Protocol C12.Matrix Sampling
variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]

theorem information (p : Prior I) (r : I → Nat → Bool) (h n k : Nat)
    (t : Tree Nat) (out : History → S) :
    let K := fun i => channel (r i) .aux h n k t out
    let R := channel (fun _ => false) .ref h n k t out
    (∀ i, ∑ s, K i s = 1) ∧ (∑ s, R s = 1) ∧
    (∀ i, hockey k (K i) R = 0) ∧ expLeak p K ≤ 4^k ∧
    (∀ E : I → S → Bool, 1-4^k*successMass p (fun _ => R) E ≤ 1-successMass p K E) := by
  intro K R
  have dom (i : I) (s : S) : K i s ≤ 4^k*R s := by
    unfold K R channel
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast dominated (r i) h n k t (fun l => if out l = s then 1 else 0)
  exact ⟨fun i => channel_norm _ _ _ _ _ _ _,channel_norm _ _ _ _ _ _ _,
    fun i => hockey_zero _ _ _ (dom i),leakage_bound _ _ _ _ (channel_norm _ _ _ _ _ _ _)
      (fun i _ => dom i),failure_bound _ _ _ _ (fun i _ => dom i)⟩

def probeSet (xs : List Nat) (n : Nat) (l : History) : Fin xs.length → Bool :=
  fun j => decide (xs[j] ∈ (probePositions l).take n)

theorem probe_leak (p : Prior I) (r : I → Nat → Bool) (xs : List Nat) (π : Policy)
    (n k : Nat) :
    expLeak p (fun i => channel (r i) .aux xs.length n k
      (compile π xs.length [] xs) (probeSet xs n)) ≤ 4^k :=
  (information p r _ n k _ (probeSet xs n)).2.2.2.1

theorem preassigned_event (r : Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (π : Policy) (n k : Nat) :
    (law r .aux xs.length n k (compile π xs.length [] xs) (win r n k):ℝ) / 4^xs.length =
      chance xs n k π r r := by
  let t := compile π xs.length [] xs
  have legal := compile_legal π xs.length [] xs [] xs nd (by simp) (by simp)
  have eq (e : Adaptive.Env) : first xs n π r e = preRun r e xs.length n t := by
    rw [Audit.horizon_prefix xs r e t n legal.1 legal.2]
    unfold first Adaptive.play
    rw [execute_tree_agree]
  rw [law_win,show realMode .aux = true from rfl,← preassigned_mass r xs nd (fun _ => 0) n k t [] legal.1 legal.2]
  simp only [chance,rs_cast,noises,noise_total,eq,noise_length,Nat.cast_pow,Nat.cast_ofNat]
end C12.Aux
