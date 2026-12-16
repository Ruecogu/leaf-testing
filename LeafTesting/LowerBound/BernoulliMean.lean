import LeafTesting.Construction.BernoulliClass
import LeafTesting.Probability.PrivateMean
/- Replay the table-dependent part of RowAverage, RealLoss and PrivateMean.
   All table-independent sums, measurability lemmas and constants are shared. -/
open MeasureTheory
noncomputable section
namespace C12.Matrix.Ber
open Params Sampling Adaptive Protocol
def bench (T : Nat) (ht : start ≤ T) (i : Nat) (l : List Nat) (e : Env) :=
  Trace.comparator (marks ht i ∘ atPos l) e (List.range T)

def cost (T : Nat) (ht : start ≤ T) (rule : List Nat → Policy)
    (i : Nat) (l : List Nat) (e : Env) :=
  Trace.learner (marks ht i ∘ atPos l) e (play (List.range T) (rule l) (marks ht i ∘ atPos l) e)

private theorem agg_swap (T : Nat) (f : Nat → List Nat → Env → Nat) :
    aggregate T f = weighted (draws (cols T) T) (fun _ ↦ 1) (fun l ↦
      weighted (rows T) (fun _ ↦ 1) (fun i ↦ productSum (List.range T) (fun _ ↦ 0) (f i l))) := by
  rw [weighted_swap]
  simp only [aggregate, total, weighted, Nat.one_mul]

theorem row_average {T k n : Nat} (ht : start ≤ T) (p : Ready T k n) (big : Huge T)
    (q : PaperOK T k n (tables T)) (rule : List Nat → Policy) :
    1024 * aggregate T (bench T ht) + 127*(n+1)*(T^5*((T^3)^T*4^T)) ≤
    1024 * aggregate T (cost T ht rule) := by
  let ls := draws (cols T) T
  let xs := List.range T
  let r := fun l i ↦ marks ht i ∘ atPos l
  let ok := okList (rows T) (marks ht) (n/2)
  let d := fun l ↦ if ok l then margin n else 0
  let cap := fun l ↦ if ok l then T^5 / 4^(2*k) else T^5
  let gain := fun l ↦ d l * (4^T * T^5 - 4^(k-1)*(cap l * 4^T))
  let B := fun l ↦ base xs (fun _ ↦ 0) (rows T) (fun _ ↦ 1) (r l)
  let L := fun l ↦ risk xs (fun _ ↦ 0) (rule l) (rows T) (fun _ ↦ 1) (r l)
  have wm : weighted (rows T) (fun _ ↦ 1) (fun _ ↦ 1) = T^5 := by
    change total (rows T) (fun _ ↦ 1*1) = _
    rw [total_const,Nat.mul_one,rows,indices_length]
  have b := weighted_mono ls (fun _ ↦ 1) (fun l ↦ 2 * B l + gain l) (fun l ↦ 2 * L l) (by
    intro l hl
    have recov : xs.map (atPos l) = l := by
      have a := rebuild l
      rwa [draw_length _ _ _ hl] at a
    unfold gain
    rw [← wm, show 4^T = 4^xs.length by simp [xs]]
    apply fixed_pool xs (fun _ ↦ 0) (rule l) (rows T) (fun _ ↦ 1) (r l)
      List.nodup_range n k (d l) (cap l) p.hk
    · intro i hi
      unfold d
      split
      next e =>
        apply p.marks
        have m := (ok_marks p _ _ l e).2 i hi
        rw [← recov] at m
        simpa only [hits,List.filter_map,List.length_map] using m
      next => exact Nat.zero_le _
    · intro s len ns sub
      unfold cap
      split
      next e =>
        apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
        unfold r
        rw [Nat.mul_comm, Columns.projected_tail]
        have inj := inj_of_map xs (atPos l) (by rw [recov]; exact (ok_marks p _ _ l e).1)
        apply marks_tail ht q _ (by simpa) (Columns.project_nd _ _ inj s ns sub)
        intro j hj
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
        apply draw_subset _ _ l hl
        have h := List.mem_map_of_mem (f := atPos l) (sub hu)
        rwa [recov] at h
      next =>
        rw [← wm]
        apply weighted_mono
        intro i _
        simp only [indicator]
        split <;> decide)
  rw [weighted_add,weighted_scale,weighted_scale] at b
  have half := good_half p big (cols T) (indices_nd _) (indices_length _) (rows T)
    (indices_length _) (marks ht) (by
      intro i hi
      rw [matches_table ht i hi _ (fun _ h ↦ h)]
      exact q.density i hi)
  have size : weighted ls (fun _ ↦ 1) (fun _ ↦ 1) = ls.length := by
    change total ls (fun _ ↦ 1*1) = _
    rw [total_const,Nat.mul_one]
  have h := half_gain ls (fun _ ↦ 1) ok (T^5) (4^T) (margin n) gain (by
    rw [size]
    simpa only [weighted,Nat.one_mul,total] using half) (by
    intro l _ e
    have a := tail_ratio T k (T^5) (T^5/4^(2*k)) (4^T) (by have := p.large; omega)
      p.hk p.hi (Nat.mul_div_le _ _)
    simp only [gain,d,cap,e,↓reduceIte]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (margin n) a)
  have cnt : ls.length = (T^3)^T := by rw [draws_length,cols,indices_length]
  rw [size,cnt, Nat.mul_comm _ (T^5)] at h
  have step : 127*(n+1)*(T^5*((T^3)^T*4^T)) ≤ 2*(T^5*(127*margin n*((T^3)^T*4^T))) := by
    calc
      _ ≤ 127*(2*margin n)*(T^5*((T^3)^T*4^T)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold margin; omega))
      _ = _ := by ac_rfl
  rw [agg_swap,agg_swap]
  change 1024*weighted ls (fun _ ↦ 1) B + _ ≤ 1024*weighted ls (fun _ ↦ 1) L
  omega

variable {Ω : Type} [MeasurableSpace Ω]
theorem cost_measurable (T : Nat) (ht : start ≤ T) (rule : Ω → List Nat → Policy)
    (hr : LegalRandom rule) (i : Nat) (l : List Nat) (e : Adaptive.Env) :
    Measurable (fun ω ↦ (cost T ht (rule ω) i l e : ℝ)) := by
  have ops : EventOps (fun p : Ω → Prop ↦ MeasurableSet {ω | p ω}) :=
    ⟨MeasurableSet.univ, MeasurableSet.empty, fun ha hb ↦ ha.inter hb, fun ha hb ↦ ha.union hb⟩
  intro s _
  exact learner_preimage ops (fun ω ↦ rule ω l) (hr l)
    (marks ht i ∘ Sampling.atPos l) e (List.range T).length [] (List.range T)
    (fun n ↦ (n : ℝ) ∈ s)

theorem cost_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Nat)
    (ht : start ≤ T) (rule : Ω → List Nat → Policy) (hr : LegalRandom rule)
    (i : Nat) (l : List Nat) (e : Adaptive.Env) :
    Integrable (fun ω ↦ (cost T ht (rule ω) i l e : ℝ)) μ := by
  refine (integrable_const (μ := μ) (T : ℝ)).mono'
    (cost_measurable T ht rule hr i l e).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro ω
  have h : cost T ht (rule ω) i l e ≤ (List.range T).length :=
    learner_le_fuel (rule ω l) (marks ht i ∘ Sampling.atPos l) e _ [] (List.range T)
  rw [List.length_range] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr h

def gap (T : Nat) (ht : start ≤ T) (rule : List Nat → Policy) (i : Nat) : ℝ :=
  ((sampleSum T (cost T ht rule i) : ℝ) - sampleSum T (bench T ht i)) / volume T
theorem gap_average {T k n : Nat} (ht : start ≤ T) (p : Ready T k n)
    (big : Huge T) (q : PaperOK T k n (tables T)) (rule : List Nat → Policy) :
    ((rows T).length : ℝ)*(127*((n:ℝ)+1)/1024) ≤ rs (rows T) (gap T ht rule) := by
  unfold gap
  rw [rs_diff,rows,indices_length]
  have t : 0 < T := by have := p.large; omega
  have v : 0 < volume T := by unfold volume; positivity
  apply (le_div_iff₀ v).mpr
  change ((T^5 : Nat) : ℝ) * _ * volume T ≤
    (aggregate T (cost T ht rule) : ℝ) - aggregate T (bench T ht)
  have b : 1024 * (aggregate T (bench T ht) : ℝ) +
      127*((n:ℝ)+1)*((T:ℝ)^5*volume T) ≤ 1024*(aggregate T (cost T ht rule) : ℝ) := by
    unfold volume
    exact_mod_cast row_average ht p big q rule
  rw [Nat.cast_pow]
  linarith only [b]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem gap_integrable (T : Nat) (ht : start ≤ T) (rule : Ω → List Nat → Policy)
    (hr : LegalRandom rule) (i : Nat) :
    Integrable (fun ω ↦ gap T ht (rule ω) i) μ := by
  have h : Integrable (fun ω ↦ (sampleSum T (cost T ht (rule ω) i) : ℝ)) μ := by
    apply total_int μ _ (fun l ω ↦ productSum (List.range T) (fun _ ↦ 0)
      (cost T ht (rule ω) i l))
    intro l
    simp only [← noise_total]
    exact total_int μ _ (fun e ω ↦ cost T ht (rule ω) i l e) (cost_integrable μ T ht rule hr i l)
  exact (h.sub (integrable_const _)).div_const _
theorem coin_lower (T : Nat) (ht : start ≤ T) (rule : Ω → List Nat → Policy)
    (hr : LegalRandom rule) : ∃ i ∈ rows T, rate T ≤ ∫ ω, gap T ht (rule ω) i ∂μ := by
  obtain ⟨k,n,p,big,q⟩ := selected T ht
  have ne : rows T ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [rows,indices_length]
    have := p.large
    exact Nat.pow_pos (by omega)
  obtain ⟨i,hi,b⟩ := extract_mean μ (rows T) ne (fun i ω ↦ gap T ht (rule ω) i)
    (gap_integrable μ T ht rule hr) _ (fun ω ↦ gap_average ht p big q (rule ω))
  refine ⟨i,hi,?_⟩
  unfold rate
  rw [real_k p]
  exact (real_rate p).trans b
end C12.Matrix.Ber
