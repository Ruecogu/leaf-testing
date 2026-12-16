import LeafTesting.Marginal.ExpBlock
import LeafTesting.Probability.DCount
namespace C12.Matrix.Ber
open MeasureTheory Marginal Original Params

theorem pair_exact {N T : ℕ} (hn : start ≤ N) (ν : Measure X)
    [IsProbabilityMeasure ν] (w : ℝ)
    (atom : ∀ x : X, x.val.1 = N → ν.real {x} = w / (N:ℝ)^3)
    (a b : Fin T) (d : a ≠ b) :
    (Measure.pi (fun _ : Fin T => ν)).real {s | (s a).val.1 = N ∧ s a = s b} =
      w^2/(N:ℝ)^3 := by
  let y := fun c : Fin (N^3) => point hn (c.val+1)
  have good (c : Fin (N^3)) : (y c).val = (N,c.val+1) := by
    simp [y,point]
  let E := fun c : Fin (N^3) => (({a,b} : Finset (Fin T)) : Set (Fin T)).pi (fun _ => {y c})
  have split : {s : Fin T → X | (s a).val.1 = N ∧ s a = s b} = ⋃ c, E c := by
    ext s
    constructor
    · rintro ⟨v,e⟩
      have hv := (s a).property.2
      rw [v] at hv
      let c : Fin (N^3) := ⟨(s a).val.2-1,by omega⟩
      have yc : y c = s a := by
        apply Subtype.ext
        rw [good]
        exact Prod.ext v.symm (Nat.sub_add_cancel hv.1)
      exact Set.mem_iUnion.mpr ⟨c,by simp [E,yc,e]⟩
    · intro h
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp h
      have ea : s a = y c := hc a (by simp)
      have eb : s b = y c := hc b (by simp)
      exact ⟨by rw [ea,good],ea.trans eb.symm⟩
  have dis : Pairwise (fun c j => Disjoint (E c) (E j)) := by
    intro c j ne
    refine Set.disjoint_left.mpr ?_
    intro s h g
    have eq : y c = y j := (show s a = y c from h a (by simp)).symm.trans (g a (by simp))
    have u := congrArg Subtype.val eq
    rw [good,good] at u
    exact ne (Fin.ext (Nat.succ.inj (congrArg Prod.snd u)))
  have one (c : Fin (N^3)) :
      (Measure.pi (fun _ : Fin T => ν)).real (E c) = (w/(N:ℝ)^3)^2 := by
    have v : (y c).val.1 = N := by rw [good]
    simp only [E,Measure.real,Measure.pi_pi_finset,Finset.prod_const,
      ENNReal.toReal_pow,Finset.card_pair d]
    exact congrArg (fun t : ℝ => t^2) (atom _ v)
  rw [split,measureReal_iUnion_fintype dis (fun c => (Set.to_countable _).measurableSet)]
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  have np : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < start) hn
  field_simp

theorem pure_bad (T : ℕ) (ht : start ≤ T) :
    (Measure.pi (fun _ : Fin T => muT T ht)).real (collision T T ∪ lowRows ht T) ≤
      (T:ℝ)*(T-1)/(2*T^3)+(T:ℝ)^5*Real.exp (-probParam T*T/24) ∧
    (T:ℝ)*(T-1)/(2*T^3)+(T:ℝ)^5*Real.exp (-probParam T*T/24) ≤ 1/(2*T)+1/T := by
  let z := point (Nat.le.step ht) 1
  have off : Measure.dirac z {x : X | x.val.1 = T} = 0 := by
    have zz : z.val.1 = T+1 := by unfold z point; split <;> rfl
    simp [zz]
  obtain ⟨a,b,c⟩ := bad_block (T := T) ht 1 le_rfl (Measure.dirac z) off (by simp)
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.two_mul_choose_two T)
  have t : 1 ≤ T := le_trans (by decide : 1 ≤ start) ht
  push_cast [Nat.cast_sub t] at h
  have eq : (T:ℝ)*(T-1)/(2*T^3) = (T.choose 2:ℝ)/T^3 := by rw [← h]; ring
  rw [eq]
  simp only [tsub_self,zero_smul,one_smul,add_zero,ENNReal.toReal_one,one_pow,mul_one] at a b
  exact ⟨a,add_le_add b c⟩
theorem mixed_collision {N T : ℕ} (hn : start ≤ N) (w : ENNReal) (hw : w ≤ 1)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (off : ρ {x : X | x.val.1 = N} = 0)
    (a b : Fin T) (d : a ≠ b) :
    let ν := w • muT N hn + (1-w) • ρ
    (Measure.pi (fun _ : Fin T => ν)).real {s | (s a).val.1 = N ∧ s a = s b} =
      w.toReal^2/(N:ℝ)^3 := by
  intro ν
  have pr := mu_prob N hn
  have prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν,add_comm w,tsub_add_cancel_of_le hw]
  exact pair_exact hn ν w.toReal (block_atom hn w hw ρ off) a b d

theorem row_statistics {N T : ℕ} (hn : start ≤ N) (w : ENNReal) (hw : w ≤ 1)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (tw : (T:ℝ)*w.toReal = N)
    (i : ℕ) (hi : i ∈ rows N) :
    let ν := w • muT N hn + (1-w) • ρ
    let b := predict (target hn i)
    let p := ν.real {x | b x = true}
    let P := Measure.pi (fun _ : Fin T => ν)
    let C := fun s : Fin T → X => cnt (fun j => b (s j))
    (∀ j : ℕ, P.real {s | C s = j} = (T.choose j:ℝ)*p^j*(1-p)^(T-j)) ∧
    Integrable (fun s => (C s:ℝ)) P ∧ (∫ s, (C s:ℝ) ∂P) = T*p ∧
    3*probParam N*N/4 ≤ T*p := by
  intro ν b p P C
  have pr := mu_prob N hn
  have prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν,add_comm w,tsub_add_cancel_of_le hw]
  refine ⟨row_binomial p measureReal_nonneg (by unfold p; rw [← probReal_univ (μ := ν)]; exact measureReal_mono (Set.subset_univ _)) T ν b rfl,?_⟩
  let f := fun j (s : Fin T → X) => if b (s j) then (1:ℝ) else 0
  have each (j : Fin T) : Integrable (f j) P ∧ (∫ s, f j s ∂P) = p := by
    let A : Set (Fin T → X) :=
      (({j} : Finset (Fin T)) : Set (Fin T)).pi (fun _ => {x | b x = true})
    have hm : MeasurableSet A := (Set.to_countable A).measurableSet
    have im : Measurable (f j) := measurable_of_countable _
    have hp (s) : 0 ≤ f j s := by unfold f; split <;> norm_num
    constructor
    · apply (integrable_const (μ := P) (1:ℝ)).mono' im.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun s => by unfold f; split <;> simp)
    have e : (fun s => ENNReal.ofReal (f j s)) = A.indicator (fun _ => (1:ENNReal)) := by
      funext s
      cases h : b (s j) <;> simp [A,f,h]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
      im.aestronglyMeasurable,e,lintegral_indicator hm,lintegral_const]
    simp only [Measure.restrict_apply_univ,one_mul,P,A,Measure.pi_pi_finset,
      Finset.prod_singleton,p,Measure.real]
  have sum : (fun s => (C s:ℝ)) = fun s => ∑ j, f j s := by
    funext s
    simp [C,cnt,f]
  rw [sum]
  have it (j : Fin T) (_ : j ∈ Finset.univ) := (each j).1
  refine ⟨integrable_finsetSum _ it,?_,?_⟩
  · rw [integral_finsetSum _ it]
    simp [fun j => (each j).2]
  · have h : 3*(probParam N*N) ≤ 4*T*p := exact_density hn w hw ρ tw i hi
    linarith
end C12.Matrix.Ber
