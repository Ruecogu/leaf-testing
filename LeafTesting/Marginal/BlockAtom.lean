import LeafTesting.Marginal.MarginalValue
namespace C12.Marginal
open MeasureTheory C12.Matrix Sampling

private theorem count_total (l : List Nat) (a : Nat) :
    total l (fun c ↦ if c = a then 1 else 0) = l.count a := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp [total, List.count_cons] at ih ⊢
    rw [ih, Nat.add_comm]

theorem block_atom {N : Nat} (h : start ≤ N) (w : ENNReal) (_hw : w ≤ 1)
    (ρ : Measure X) (off : ρ {x : X | x.val.1 = N} = 0) (x : X) (hx : x.val.1 = N) :
    (w • muT N h + (1-w) • ρ).real {x} = w.toReal / (N:ℝ)^3 := by
  -- The singleton identity also holds outside the probability-weight range.
  classical
  have zero : ρ {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) off
  have mem : x.val.2 ∈ cols N := by
    apply (mem_indices _ _).mpr
    rw [← hx]
    exact x.property.2
  have col (c : Nat) (hc : c ∈ cols N) : point h c = x ↔ c = x.val.2 := by
    have valid := (mem_indices _ _).mp hc
    simp only [point, dite_eq_left valid, Subtype.ext_iff]
    exact ⟨fun e ↦ congrArg Prod.snd e,fun e ↦ Prod.ext hx.symm e⟩
  have atom : (muT N h).real {x} = 1 / (N:ℝ)^3 := by
    have a := mu_apply N h (fun y ↦ decide (y = x))
    simp only [decide_eq_true_eq, Set.ofPred_eq_eq_singleton, inputP] at a
    have cnt : total (cols N) (fun c ↦ if point h c = x then 1 else 0) = 1 := by
      refine Eq.trans ?_ ((count_total (cols N) x.val.2).trans (List.nodup_iff_count_eq_one.mp (indices_nd _) _ mem))
      apply congrArg List.sum
      apply List.map_congr_left
      intro c hc
      simp [col c hc]
    rw [cnt,Nat.cast_one] at a
    exact a
  rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    zero, mul_zero, add_zero, ENNReal.toReal_mul, ← Measure.real, atom, ← mul_div_assoc, mul_one]

end C12.Marginal
