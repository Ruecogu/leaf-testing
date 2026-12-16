import LeafTesting.Construction.TrialParams
import LeafTesting.Construction.TableTrials
import LeafTesting.Construction.HeavyDecay
import LeafTesting.Construction.RectangleDecay
namespace C12.Original
open C12.Matrix
set_option maxHeartbeats 800000 in
theorem bernoulli_table (T : ℕ) (ht : start ≤ T) :
    let k := ⌈Real.logb 4 (T:ℝ)⌉₊
    let p := Real.sqrt ((k:ℝ)/T)/16
    let n := ⌊p*T⌋₊
    let b : ℝ := 1/4^(2*k)
    ∃ (lo : 0 ≤ p) (hi : p ≤ 1),
      let P := iid (iid (coin p lo hi) (T^3)) (T^5)
      P.Pr (sparse p) ≤ 1/T ∧ P.Pr (heavy k n b) ≤ 1/T ∧ P.Pr rect ≤ 1/T ∧
        ∃ x, 0 < P.w x ∧ ¬ sparse p x ∧ ¬ heavy k n b x ∧ ¬ rect x := by
  intro k p n b
  obtain ⟨r,hk,lo,hi,sq,fl,h⟩ := trial_params T ht
  refine ⟨lo,hi,?_⟩
  intro P
  have tp : 3 < T := lt_of_lt_of_le (by decide : 3 < start) ht
  have a : P.Pr (sparse p) ≤ 1/T := by
    refine (sparse_prob p lo hi (T^5) (T^3)).trans ?_
    push_cast
    exact density_decay r hk p fl
  have c : P.Pr (heavy k n b) ≤ 1/T := by
    have sz : 4*k ≤ n := r.size
    refine (heavy_prob p lo hi (T^5) (T^3) n k r.hk (by omega)
      (Nat.one_le_pow _ _ (by omega)) h).trans ?_
    push_cast
    exact (heavy_decay r hk).2
  have d : P.Pr rect ≤ 1/T := by
    refine (rectangle_prob p lo hi (T^5) (T^3)).trans ?_
    push_cast
    exact (rectangle_decay r hk p sq).2
  refine ⟨a,c,d,good_exists P _ _ _ ?_⟩
  have u : (3:ℝ) < T := by exact_mod_cast tp
  have v := (div_lt_one (by linarith : (0:ℝ) < T)).mpr u
  exact lt_of_le_of_lt (add_le_add (add_le_add a c) d) (by rw [← add_div, ← add_div]; norm_num; exact v)
end C12.Original
