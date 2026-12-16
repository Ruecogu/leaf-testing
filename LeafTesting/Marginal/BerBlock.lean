import LeafTesting.Marginal.BerValue
import LeafTesting.Marginal.BerProjection
import LeafTesting.Marginal.BlockLower
namespace C12.Matrix.Ber
open Params MeasureTheory Marginal Filter
variable {Ω : Type} [MeasurableSpace Ω]
private theorem rs_le (l : List Nat) (f g : Nat → ℝ) (h : ∀ i ∈ l, f i ≤ g i) :
    rs l f ≤ rs l g := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [rs,List.map_cons,List.sum_cons]
    exact add_le_add (h _ (by simp)) (ih (fun j m => h j (by simp [m])))

private theorem compensate (P : Measure Ω) [IsProbabilityMeasure P]
    (l : List Nat) (ne : l ≠ []) (F G : Nat → Ω → ℝ) (c : Ω → ℝ) (m : ℝ) (mp : 0 ≤ m)
    (iF : ∀ i, Integrable (F i) P)
    (iG : ∀ i ∈ l, Integrable (G i) P ∧ (∫ w, G i w ∂P) ≤ 1/8)
    (ic : Integrable c P) (ec : (∫ w, c w ∂P) ≤ 1/8)
    (h : ∀ w, l.length * (127/128*m) ≤ rs l (fun i => F i w + m*G i w + m*c w)) :
    ∃ i ∈ l, 127/256*m ≤ ∫ w, F i w ∂P := by
  let U := fun i w => F i w + m*G i w + m*c w
  let f := fun i w => if i ∈ l then U i w else 0
  have hi (i) : Integrable (f i) P := by
    by_cases d : i ∈ l
    · simp only [f,ite_eq_left d,U]
      exact ((iF i).add ((iG i d).1.const_mul m)).add (ic.const_mul m)
    · simp [f,d]
  obtain ⟨i,d,hi⟩ := extract_mean P l ne f hi (127/128*m)
    (fun w => (h w).trans (rs_le _ _ _ (fun j e => by simp [f,e,U])))
  simp only [f,ite_eq_left d,U] at hi
  obtain ⟨ig,eg⟩ := iG i d
  have hfi : Integrable (fun w => F i w + m*G i w) P := (iF i).add (ig.const_mul m)
  rw [integral_add hfi (ic.const_mul m),
    integral_add (iF i) (ig.const_mul m),integral_const_mul,integral_const_mul] at hi
  exact ⟨i,d,by linarith [mul_le_mul_of_nonneg_left eg mp,mul_le_mul_of_nonneg_left ec mp]⟩

set_option maxHeartbeats 800000 in
theorem block_average {N k n T : Nat} (hn : start ≤ N) (p : Ready N k n)
    (q : PaperOK N k n (tables N)) (big : 128 ≤ n) (ν : Measure X) [IsProbabilityMeasure ν]
    (col : (Measure.pi (fun _ : Fin T => ν)).real (collision N T) ≤ 1/8)
    (dense : ∀ i ∈ rows N, (3:ℝ)*n ≤ 4*T*ν.real {x | predict (target hn i) x = true}) :
    127/16384 * block N ≤ V T ν := by
  apply value_lower
  rintro _ ⟨Ω,ms,μ,pr,A,ha,rfl⟩
  let P := (Measure.pi (fun _ : Fin T => ν)).prod μ
  let b := fun i => predict (target hn i)
  let r := fun i (s : Fin T → X) => b i ∘ Elim.extendInput s
  let F := fun i (w : (Fin T → X) × Ω) => Elim.excess (List.range T) (act T A w.1 w.2) (r i w.1)
  let G := fun i (w : (Fin T → X) × Ω) => if 2*hits (r i w.1) (List.range T) < n then (1:ℝ) else 0
  let E := collision N T ×ˢ (Set.univ : Set Ω)
  let c := E.indicator (fun _ => (1:ℝ))
  have me : MeasurableSet E := (Set.to_countable _).measurableSet.prod MeasurableSet.univ
  have cm : Measurable c := measurable_const.indicator me
  have ic : Integrable c P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono' cm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro w
    by_cases h : w ∈ E <;> simp [c,h]
  have ec : (∫ w, c w ∂P) ≤ 1/8 := by
    have eo : (fun w => ENNReal.ofReal (c w)) = E.indicator (fun _ => (1:ENNReal)) := by
      funext w
      by_cases h : w ∈ E <;> simp [c,h]
    have hp : ∀ w, 0 ≤ c w := by intro w; by_cases h : w ∈ E <;> simp [c,h]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
      cm.aestronglyMeasurable,eo,lintegral_indicator me,lintegral_const]
    simpa [P,E,Measure.real,Measure.prod_prod] using col
  let m := (margin n:ℝ)/2
  have mp : 0 ≤ m := by unfold m; positivity
  have ne : rows N ≠ [] := List.ne_nil_of_length_pos (by
    rw [rows,indices_length]; exact Nat.pow_pos (by have := p.large; omega))
  have low (w : (Fin T → X) × Ω) : (rows N).length*(127/128*m) ≤
      rs (rows N) (fun i => F i w + m*G i w + m*c w) := by
    by_cases h : w.1 ∈ collision N T
    · have eq (l : List Nat) : l.length*(127/128*m) = rs l (fun _ => 127/128*m) := by
        induction l with
        | nil => simp [rs]
        | cons i l ih =>
          simp only [rs,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
          linarith only [ih]
      rw [eq]
      apply rs_le
      intro i _
      have l : 0 ≤ F i w := (Star.excess_bounds _ _ _).1
      have g : 0 ≤ G i w := by unfold G; split <;> norm_num
      rw [show c w = 1 from Set.indicator_of_mem (show w ∈ E from ⟨h,trivial⟩) _]
      linarith [mul_nonneg mp g]
    · have cw : c w = 0 := Set.indicator_of_notMem (fun hw : w ∈ E => h hw.1) _
      simp only [cw,mul_zero,add_zero]
      exact soft_pool p _ _ (projected hn q _ (outside h))
  obtain ⟨i,_,est⟩ := compensate P (rows N) ne F G c m mp
    (fun i => Star.excess_int T (act T A) (fun s => ha _) P (r i))
    (fun i hi => low_count T n big ν μ (b i) (dense i hi)) ic ec low
  refine ⟨target hn i,le_trans ?_ est⟩
  unfold block m
  rw [real_k p]
  have l : n+1 ≤ 2*margin n := by unfold margin; omega
  have a := (Nat.cast_le (α := ℝ)).mpr l
  push_cast at a
  linarith only [a,real_rate p]

theorem eq_block {N T : Nat} (hn : start ≤ N) (w : ENNReal) (hw : w ≤ 1)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (off : ρ {x : X | x.val.1 = N} = 0)
    (tw : (T:ℝ)*w.toReal = N) :
    127/16384 * block N ≤ V T (w • muT N hn + (1-w) • ρ) := by
  obtain ⟨k,n,p,_,q⟩ := selected N hn
  have big : 128 ≤ n := by
    have kbig : 32 ≤ k := by
      by_contra! e
      have g := p.hi.trans (Nat.pow_le_pow_right (by decide : 0 < 4) (show k ≤ 31 by omega))
      exact (by decide : ¬start ≤ 4^31) (hn.trans g)
    have := p.size
    omega
  let ν := w • muT N hn + (1-w) • ρ
  have pr := mu_prob N hn
  have prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν,add_comm w,tsub_add_cancel_of_le hw]
  exact block_average hn p q big ν (collision_bound N T hn ν w.toReal tw
    (block_atom hn w hw ρ off)) (block_density hn q w hw ρ tw)

theorem all_blocks : BlockBound := by
  intro N T hn j hj ρ pr off e
  subst T
  have le : Star.weight (j-1) ≤ 1 := by
    unfold Star.weight
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  exact eq_block hn _ le ρ off (block_weight N j hj)

theorem marginal_lower (r : ℕ → ℝ) (hr : ∀ T : ℕ, 0 < T → 0 < r T)
    (little : Tendsto (fun T ↦ r T / scale T) atTop (nhds 0)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∃ t : Nat → Nat, StrictMono t ∧
      Tendsto (fun j => V (t j) μ / r (t j)) atTop atTop :=
  subsequence all_blocks r hr little


end C12.Matrix.Ber
