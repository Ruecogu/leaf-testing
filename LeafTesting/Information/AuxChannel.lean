import LeafTesting.Information.AuxLaw
namespace C12.Aux
open Protocol

theorem law_sum {S : Type} [Fintype S] (r : Nat → Bool) (m : Mode) (h n k : Nat)
    (t : Tree Nat) (f : S → History → Nat) :
    ∑ s, law r m h n k t (f s) = law r m h n k t (fun l => ∑ s, f s l) := by
  induction h generalizing n k t f with
  | zero => simp [law]
  | succ h ih =>
    cases t with
    | stop => simp [law,Finset.mul_sum]
    | skip p t =>
      simp only [law, ← Finset.mul_sum]
      rw [ih n k t (fun s l => f s (.skip p :: l))]
    | probe p z o =>
      let k' := if r p then k-1 else k
      have a := ih (n-1) k' o (fun s l => f s (.probe p true :: l))
      have b := ih (n-1) k' z (fun s l => f s (.probe p false :: l))
      unfold k' at a b
      cases c : active m n k && r p <;>
        simp only [law,c,Bool.false_eq_true,↓reduceIte,Finset.sum_add_distrib,
          ← Finset.mul_sum,a,b]

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def channel (r : Nat → Bool) (m : Mode) (h n k : Nat)
    (t : Tree Nat) (out : History → S) (s : S) : ℝ :=
  (law r m h n k t (fun l => if out l = s then 1 else 0) : ℝ)/4^h

theorem channel_norm (r : Nat → Bool) (m : Mode) (h n k : Nat)
    (t : Tree Nat) (out : History → S) :
    ∑ s, channel r m h n k t out s = 1 := by
  unfold channel
  rw [← Finset.sum_div, ← Nat.cast_sum,
    law_sum r m h n k t (fun s l => if out l = s then 1 else 0)]
  simp [norm]

end C12.Aux
