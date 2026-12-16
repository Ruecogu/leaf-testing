import LeafTesting.Information.FanoRange

namespace C12.Aux
open Protocol Probe C12.Matrix Sampling
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]

theorem channel_event (r : ℕ → Bool) (m : Mode) (h n k : ℕ) (t : Tree ℕ)
    (out : History → S) (E : S → Bool) :
    (∑ s, if E s then channel r m h n k t out s else 0) =
      (law r m h n k t (fun l ↦ if E (out l) then 1 else 0) : ℝ)/4^h := by
  let f := fun s l ↦ if out l = s then (if E s then 1 else 0 : ℕ) else 0
  have a (s : S) : (if E s then channel r m h n k t out s else 0) =
      (law r m h n k t (f s):ℝ)/4^h := by
    cases e : E s <;> simp [channel,f,e,norm]
  have b : (fun l ↦ ∑ s, f s l) = fun l ↦ if E (out l) then 1 else 0 := by
    funext l
    simp [f]
  simp_rw [a]
  rw [← Finset.sum_div,← Nat.cast_sum,law_sum,b]

theorem ref_same (r : ℕ → Bool) (h n k j : ℕ) (t : Tree ℕ) (f : History → ℕ) :
    law (fun _ ↦ false) .ref h n j t f = law r .ref h n k t f := by
  induction h generalizing n k j t f with
  | zero => rfl
  | succ h ih =>
    cases t with
    | stop => rfl
    | skip p t => simp only [law,ih n k j]
    | probe p z o =>
      simp only [law,active,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      rw [ih (n-1) (if r p then k-1 else k) j z,
          ih (n-1) (if r p then k-1 else k) j o]

theorem reference_event (r : ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (π : Policy) (n k : ℕ) :
    (law (fun _ ↦ false) .ref xs.length n k (compile π xs.length [] xs) (win r n k) : ℝ)
      /4^xs.length = chance xs n k π r (fun _ ↦ false) := by
  let t := compile π xs.length [] xs
  have legal := compile_legal π xs.length [] xs [] xs nd (by simp) (by simp)
  have eq (e : Adaptive.Env) : first xs n π (fun _ ↦ false) e =
      preRun (fun _ ↦ false) e xs.length n t := by
    rw [Audit.horizon_prefix _ _ _ _ _ legal.1 legal.2]
    unfold first Adaptive.play
    rw [execute_tree_agree]
  rw [ref_same r _ _ k,law_win,show realMode .ref = false from rfl,
    ← preassigned_reference_mass r xs nd (fun _ ↦ 0) n k t [] legal.1 legal.2]
  simp only [chance,rs_cast,noises,noise_total,eq,noise_length,Nat.cast_pow,Nat.cast_ofNat]

variable {I : Type} [Fintype I]
def rho (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (n k : ℕ) (π : Policy) :=
  ∑ i, p.weight i * chance xs n k π (r i) (fun _ ↦ false)

theorem rho_le (p : Prior I) (r : I → ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup)
    (n k : ℕ) (π : Policy) (b : ℝ)
    (cap : ∀ u : List ℕ, u.length ≤ n → u.Nodup → u ⊆ xs → score p.weight r k u ≤ b) :
    rho p r xs n k π ≤ b := by
  let z := fun _ : ℕ ↦ false
  exact reference_mean (noises xs) (ne xs) p.weight
    (fun i e ↦ (indicator (r i) k (first xs n π z e) : ℝ)) b (by
      intro e
      obtain ⟨l,d,s⟩ := first_valid xs nd n π z e
      exact cap _ l d s)
end
end C12.Aux
