import LeafTesting.Marginal.BlockCollision
namespace C12.Marginal
open MeasureTheory C12.Matrix

theorem collision_sharp (N T : Nat) (hn : start ≤ N) (ν : Measure X)
    [IsProbabilityMeasure ν] (w : ℝ) (tw : T*w = (N:ℝ))
    (atom : ∀ x : X, x.val.1 = N → ν.real {x} = w / (N:ℝ)^3) :
    (Measure.pi (fun _ : Fin T => ν)).real (collision N T) ≤
      (T.choose 2 : ℝ)*w^2/(N:ℝ)^3 ∧
    (T.choose 2 : ℝ)*w^2/(N:ℝ)^3 ≤ 1/(2*(N:ℝ)) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < start) hn
  refine ⟨?_,?_⟩
  · let P := Measure.pi (fun _ : Fin T => ν)
    let y := fun c : Fin (N^3) => point hn (c.val+1)
    let U := (Finset.univ : Finset (Fin T)).powersetCard 2
    let I := ↥U × Fin (N^3)
    let E := fun z : I => (z.1.val : Set (Fin T)).pi (fun _ => {y z.2})
    have sub : collision N T ⊆ ⋃ z, E z := by
      rintro s ⟨a,b,d,v,e⟩
      have hv := (s a).property.2
      rw [v] at hv
      let c : Fin (N^3) := ⟨(s a).val.2-1,by omega⟩
      have yc : y c = s a := by
        have t : c.val+1 = (s a).val.2 := Nat.sub_add_cancel hv.1
        unfold y
        rw [t,point,dite_eq_left hv]
        exact Subtype.ext (Prod.ext v.symm rfl)
      have hu : ({a,b} : Finset (Fin T)) ∈ U :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair d⟩
      apply Set.mem_iUnion.mpr
      refine ⟨(⟨{a,b},hu⟩,c),?_⟩
      simp [E,yc,e]
    have one (z : I) : P.real (E z) ≤ (w / (N:ℝ)^3)^2 := by
      have v : (y z.2).val.1 = N := by unfold y point; split <;> rfl
      have hc := (Finset.mem_powersetCard.mp z.1.property).2
      simp only [P,E,Measure.real,Measure.pi_pi_finset,Finset.prod_const,
        ENNReal.toReal_pow,hc]
      exact le_of_eq (congrArg (fun t : ℝ => t^2) (atom _ v))
    refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans
      ((Finset.sum_le_sum (fun z _ => one z)).trans ?_))
    simp only [I,U,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_coe,Finset.card_powersetCard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
    exact le_of_eq (by field_simp)
  · have b : 2 * T.choose 2 ≤ T^2 := by
      rw [Nat.two_mul_choose_two,Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have br : 2 * (T.choose 2:ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast b
    have h := mul_le_mul_of_nonneg_right br (sq_nonneg w)
    rw [← mul_pow,tw] at h
    calc
      _ ≤ (N:ℝ)^2/2/N^3 := div_le_div_of_nonneg_right (by linarith only [h]) (by positivity)
      _ = _ := by field_simp

end C12.Marginal
