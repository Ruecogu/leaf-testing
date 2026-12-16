import LeafTesting.Construction.IndicatorTail
import LeafTesting.Construction.RectangleProb
import LeafTesting.Construction.SmallSets
import LeafTesting.Construction.BinomialRate
namespace C12.Original
open Finset
noncomputable section
theorem count_card {A : Type} (E : A → Prop) [DecidablePred E] {N : ℕ} (x : Fin N → A) :
    countE E x = (univ.filter (fun i => E (x i))).card := by
  unfold countE
  convert (sum_boole (R := ℝ) (fun i => E (x i)) univ) using 1
  exact sum_congr rfl fun i _ => by by_cases h : E (x i) <;> simp [h]
def sparse {M D : ℕ} (p : ℝ) (x : Fin M → Fin D → Bool) :=
  ∃ i, (univ.filter (fun j => x i j = true)).card < 3*p*D/4
def heavy {M D : ℕ} (k n : ℕ) (b : ℝ) (x : Fin M → Fin D → Bool) :=
  ∃ s : Finset (Fin D), s.card ≤ n ∧
    b*M < (univ.filter (fun i => k ≤ (s.filter (fun j => x i j = true)).card)).card
def rect {M D : ℕ} (x : Fin M → Fin D → Bool) :=
  ∃ u : Finset (Fin M), u.card = 32 ∧ ∃ v : Finset (Fin D), v.card = 16 ∧
    ∀ i ∈ u, ∀ j ∈ v, x i j = true
variable (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (M D : ℕ)
theorem sparse_prob :
    (iid (iid (coin p lo hi) D) M).Pr (sparse p) ≤ M*Real.exp (-p*D/32) := by
  let E := fun x : Fin D → Bool => (univ.filter (fun j => x j = true)).card < 3*p*D/4
  let P := iid (coin p lo hi) D
  have q : (coin p lo hi).Pr (fun b => b = true) = p := by simp [Law.Pr, Law.avg,coin]
  have a := lower_tail (coin p lo hi) D (fun b => b = true) (1/4) (by norm_num)
  rw [q,show (1-1/4)*p*D = 3*p*D/4 by ring, show -p*D*(1/4)^2/2 = -p*D/32 by ring] at a
  have e : P.Pr E ≤ Real.exp (-p*D/32) := by
    simpa [P,E,count_card] using a
  refine le_trans ((iid P M).union_le univ (fun i x => E (x i)) _ ?_) ?_
  · rintro x ⟨i,h⟩
    exact ⟨i,mem_univ _,h⟩
  suffices ∀ i ∈ (univ : Finset (Fin M)), (iid P M).Pr (fun x => E (x i)) ≤ Real.exp (-p*D/32) by
    simpa using sum_le_card_nsmul _ _ _ this
  intro i _
  simpa using (all_on P M {i} E).le.trans (by simpa using e :
    P.Pr E ^ ({i} : Finset (Fin M)).card ≤ Real.exp (-p*D/32))

theorem heavy_prob (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) (hd : 1 ≤ D)
    (h : 256*n*p ≤ k) :
    let b : ℝ := 1/4^(2*k)
    (iid (iid (coin p lo hi) D) M).Pr (heavy k n b) ≤
      ((n:ℝ)+1)*D^n*Real.exp (-2*M*(3*b/4)^2) := by
  intro b
  let P := iid (coin p lo hi) D
  let E := fun (s : Finset (Fin D)) (x : Fin D → Bool) => k ≤ (s.filter (fun j => x j = true)).card
  apply small_union (iid P M) D n hd (fun s x => b*M < (univ.filter (fun i => E s (x i))).card) _ (by positivity)
  intro s hs
  have bl : b ≤ 1/16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 16 ≤ 4^(2*k) from Nat.pow_le_pow_right (n:=4) (by decide) (show 2 ≤ 2*k by omega))
  have hq : P.Pr (E s) ≤ b/4 := by
    obtain ⟨u,v,w⟩ := choose_rate n k hk hkn p lo h
    refine (subset_prob p lo hi D n k s hs).trans (u.trans (v.trans (w.trans ?_)))
    unfold b
    rw [div_div, ← pow_succ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  simpa [count_card] using upper_tail P M (E s) b (by unfold b; positivity) bl hq
end
end C12.Original
