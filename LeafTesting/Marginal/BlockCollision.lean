import LeafTesting.Marginal.MarginalValue
namespace C12.Marginal
open MeasureTheory C12.Matrix
def collision (N T : Nat) : Set (Fin T → X) :=
  {s | ∃ a b, a ≠ b ∧ (s a).val.1 = N ∧ s a = s b}

theorem outside {N T : Nat} {s : Fin T → X} (h : s ∉ collision N T) :
    ∀ a < T, ∀ b < T, (Elim.extendInput s a).val.1 = N →
      Elim.extendInput s a = Elim.extendInput s b → a = b := by
  intro a ha b hb m e
  simp only [Elim.extendInput,dite_eq_left ha,dite_eq_left hb] at m e
  exact by_contra fun d => h ⟨⟨a,ha⟩,⟨b,hb⟩,fun q => d (congrArg Fin.val q),m,e⟩

theorem collision_bound (N T : Nat) (hn : start ≤ N) (ν : Measure X)
    [IsProbabilityMeasure ν] (w : ℝ) (tw : T*w = (N:ℝ))
    (atom : ∀ x : X, x.val.1 = N → ν.real {x} = w / (N:ℝ)^3) :
    (Measure.pi (fun _ : Fin T => ν)).real (collision N T) ≤ 1/8 := by
  let P := Measure.pi (fun _ : Fin T => ν)
  let y := fun c : Fin (N^3) => point hn (c.val+1)
  let I := Fin T × Fin T × Fin (N^3)
  let E := fun z : I => if z.1 = z.2.1 then (∅ : Set (Fin T → X)) else
    (({z.1,z.2.1} : Finset (Fin T)) : Set (Fin T)).pi (fun _ => {y z.2.2})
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
    apply Set.mem_iUnion.mpr
    refine ⟨(a,b,c),?_⟩
    simp [E,d,yc,e]
  have one (z : I) : P.real (E z) ≤ (w / (N:ℝ)^3)^2 := by
    have v : (y z.2.2).val.1 = N := by unfold y point; split <;> rfl
    by_cases d : z.1 = z.2.1
    · simp [E,d,sq_nonneg]
    · simp only [P,E,ite_eq_right d,Measure.real,Measure.pi_pi_finset,Finset.prod_const,
        ENNReal.toReal_pow,Finset.card_pair d]
      exact le_of_eq (congrArg (fun t : ℝ => t^2) (atom _ v))
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun z _ => one z)).trans ?_))
  have b : (8:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 8 ≤ start) hn
  have np : 0 < (N:ℝ) := by linarith
  simp only [I,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  calc
    _ = ((T:ℝ)*w)^2 / N^3 := by field_simp
    _ = 1/(N:ℝ) := by rw [tw]; field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) b
end C12.Marginal
