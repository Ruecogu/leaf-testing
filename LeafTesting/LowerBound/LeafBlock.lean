import LeafTesting.Probing.LeafRoutes
import LeafTesting.Integration.DPass
namespace C12.Matrix.Ber
open Params Indexed Protocol Probe Aux MeasureTheory
noncomputable section

def rowPrior (N : ℕ) (hn : start ≤ N) : Prior (Fin (N^5)) where
  weight _ := 1/(N:ℝ)^5
  nonneg _ := by positivity
  normalized := by
    have hp : 0 < N := lt_of_lt_of_le (by decide : 0 < start) hn
    simp
    field_simp

theorem row_score (N : ℕ) (hn : start ≤ N) (r : ℕ → ℕ → Bool) (k : ℕ) (s : List ℕ) :
    score (rowPrior N hn).weight (fun i ↦ r (i.val+1)) k s =
      (1/(N:ℝ)^5) * rowTail (rows N) (fun _ ↦ 1) r k s := by
  unfold score rowPrior rowTail weighted rows indices
  simp only [List.map_map,Function.comp_def,one_mul,← Finset.mul_sum]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ indicator (r (i+1)) k s) (N^5)).trans
    (by rw [← List.toFinset_range]; exact List.sum_toFinset _ List.nodup_range)

/-- Both the pure pool (T=N) and an interleaved block use this same projected table. -/
theorem leaf_block {N T : ℕ} (hn : start ≤ N) (x : ℕ → X)
    (inj : ∀ a < T, ∀ b < T, (x a).val.1 = N → x a = x b → a = b)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Policy) (meas : DecisionFibers (fun q ↦ MeasurableSet {ω | q ω}) π) :
    let k := ⌈Real.logb 4 (N:ℝ)⌉₊
    let n := ⌊Real.sqrt ((k:ℝ)/N)/16*N⌋₊
    let P := mix (noises (List.range T)) μ
    (∑ i : Fin (N^5), (1/(N:ℝ)^5) * P.real
      (event (List.range T) n k π (predict (target hn (i.val+1)) ∘ x))) ≤
        1/(4:ℝ)^(k+1) ∧ 1/(4:ℝ)^(k+1) ≤ 1/(N:ℝ) := by
  intro k n P
  obtain ⟨p,_,q,_⟩ := exact_table N hn
  let r := fun i ↦ predict (target hn i) ∘ x
  have hk : 0 < k := p.hk
  have hn' : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < start) hn
  obtain ⟨s,l,d,sub,_,b⟩ := leaf_via_cuts (rowPrior N hn) (fun i ↦ r (i.val+1))
    (List.range T) List.nodup_range n k hk
  have bound := (b Ω μ π meas).2
  rw [row_score N hn r] at bound
  have tail : (4:ℝ)^(2*k) * rowTail (rows N) (fun _ ↦ 1) r k s ≤ (N:ℝ)^5 := by
    have ht : 4^(2*k) * rowTail (rows N) (fun _ ↦ 1) r k s ≤ N^5 :=
      projected hn q x inj s l d sub
    exact_mod_cast ht
  constructor
  · refine bound.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = ((4:ℝ)^(2*k) * rowTail (rows N) (fun _ ↦ 1) r k s) / N^5 := by
        rw [show 2*k = k-1+(k+1) by omega,pow_add]
        ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr tail
  · apply one_div_le_one_div_of_le hn'
    exact_mod_cast p.hi.trans (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ k))

end
end C12.Matrix.Ber
