import LeafTesting.LowerBound.RegretLower
-- Retain the distinct draw from FixedAverage and extend it injectively beyond T.
namespace C12.Matrix.Stored
open Params Sampling Adaptive Protocol Empirical

private def labelList (xs is : List Nat) (r : Nat → Nat → Bool) :=
  is.flatMap (fun i ↦ (noiseList xs (fun _ ↦ 0)).map (labels (r i)))

private theorem labelSum (xs is : List Nat) (r : Nat → Nat → Bool) (f : (Nat → Bool) → Nat) :
    total (labelList xs is r) f = weighted is (fun _ ↦ 1)
      (fun i ↦ productSum xs (fun _ ↦ 0) (fun e ↦ f (labels (r i) e))) := by
  induction is with
  | nil => simp [total,labelList,weighted]
  | cons i is ih =>
    have a := noise_total xs (fun _ ↦ 0) (fun e ↦ f (labels (r i) e))
    simp only [total,labelList,weighted,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,List.map_cons,List.sum_cons,Nat.one_mul] at ih a ⊢
    rw [ih,a]

private theorem convert_rate {T k n V B L : Nat} (p : Ready T k n)
    (b : 512*B + 127*(n+1)*V ≤ 512*L) :
    (V:ℝ)*((127:ℝ)/8192*Real.sqrt ((T:ℝ)*k)) ≤ (L:ℝ) - B := by
  have h : 512*(B:ℝ) + 127*((n:ℝ)+1)*V ≤ 512*(L:ℝ) := by exact_mod_cast b
  have a := mul_le_mul_of_nonneg_left (real_rate p) (Nat.cast_nonneg (α := ℝ) V)
  linarith only [h,a]

theorem distinct_average (T : Nat) (ht : start ≤ T) :
    ∃ x : Nat → X, Function.Injective x ∧ ∃ ys : List (Nat → Bool), ys ≠ [] ∧ ∀ π : Policy,
      (ys.length:ℝ) * ((127:ℝ)/8192*Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ))) ≤
        rs ys (fun y ↦ (fixedLoss (List.range T) π y : ℝ) - Q predict x (List.range T) y) := by
  obtain ⟨k,n,p,big,q⟩ := selected T ht
  have tp : 0 < T := by have := p.large; omega
  have half := good_half p big (cols T) (indices_nd _) (indices_length _) (rows T)
    (indices_length _) (marks ht) (by
      intro i hi
      rw [matches_table ht i hi _ (fun _ h ↦ h)]
      exact density q i hi)
  have pos : 0 < (draws (cols T) T).length := by
    rw [draws_length,cols,indices_length]; exact Nat.pow_pos (Nat.pow_pos tp)
  obtain ⟨l,hl,ok⟩ := find_ok (draws (cols T) T) (okList (rows T) (marks ht) (n/2)) (by omega)
  let xs := List.range T
  let x : Nat → X := fun j ↦ if j < T then point ht (atPos l j)
    else ⟨(T+j+1,1),by change start ≤ T+j+1; omega,le_rfl,Nat.pow_pos (Nat.succ_pos _)⟩
  let r := fun i ↦ marks ht i ∘ atPos l
  let ys := labelList xs (rows T) r
  have recov : xs.map (atPos l) = l := by
    have a := rebuild l
    rwa [draw_length _ _ _ hl] at a
  have wm : weighted (rows T) (fun _ ↦ 1) (fun _ ↦ 1) = T^5 := by
    change total (rows T) (fun _ ↦ 1*1) = _
    rw [total_const,Nat.mul_one,rows,indices_length]
  have len : xs.length = T := List.length_range
  have size : ys.length = 4^T*T^5 := by
    have a := labelSum xs (rows T) r (fun _ ↦ 1)
    rw [total_const,Nat.mul_one] at a
    simp only [productSum_constant,len,Nat.mul_one] at a
    rw [weighted_const,wm] at a
    exact a
  have valid (a : Nat) (ha : a < T) : 1 ≤ atPos l a ∧ atPos l a ≤ T^3 := by
    apply (mem_indices _ _).mp
    apply draw_subset _ _ l hl
    have hm := List.mem_map_of_mem (f := atPos l) (List.mem_range.mpr ha)
    rwa [recov] at hm
  have inj : Function.Injective x := by
    intro a b e
    have fst := congrArg (fun v : X ↦ v.val.1) e
    by_cases ha : a < T
    · by_cases hb : b < T
      · apply inj_of_map xs (atPos l) (by rw [recov]; exact (ok_marks p _ _ l ok).1)
          a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)
        have snd := congrArg (fun v : X ↦ v.val.2) e
        simpa [x,ha,hb,point,valid a ha,valid b hb] using snd
      · simp [x,ha,hb,point,valid a ha] at fst
        omega
    · by_cases hb : b < T
      · simp [x,ha,hb,point,valid b hb] at fst
        omega
      · simpa [x,ha,hb] using fst
  refine ⟨x,inj,ys,List.ne_nil_of_length_pos (by rw [size]; positivity),?_⟩
  intro π
  have b := fixed_pool xs (fun _ ↦ 0) π (rows T) (fun _ ↦ 1) r List.nodup_range
    n k (margin n) (T^5 / 4^(2*k)) p.hk (by
      intro i hi
      apply p.marks
      have m := (ok_marks p _ _ l ok).2 i hi
      rw [← recov] at m
      simpa only [hits,List.filter_map,List.length_map] using m) (by
      intro s sl ns sub
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
      unfold r
      rw [Nat.mul_comm, Columns.projected_tail]
      have inj := inj_of_map xs (atPos l) (by rw [recov]; exact (ok_marks p _ _ l ok).1)
      apply marks_tail ht q _ (by simpa) (Columns.project_nd _ _ inj s ns sub)
      intro j hj
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
      apply draw_subset _ _ l hl
      have h := List.mem_map_of_mem (f := atPos l) (sub hu)
      rwa [recov] at h)
  rw [wm,len] at b
  have qb : total ys (Q predict x xs) ≤ base xs (fun _ ↦ 0) (rows T) (fun _ ↦ 1) r := by
    rw [show ys = labelList xs (rows T) r from rfl,labelSum]
    apply weighted_mono
    intro i _
    apply Adaptive.mono
    intro e
    apply (Q_le predict x xs (labels (r i) e) (target ht i)).trans
    apply Nat.le_of_eq
    unfold errors Trace.comparator
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply,x,ite_eq_left (List.mem_range.mp hj)]
    rfl
  have eq : total ys (fixedLoss xs π) = risk xs (fun _ ↦ 0) π (rows T) (fun _ ↦ 1) r := by
    unfold ys
    rw [labelSum]
    simp only [fixedLoss_eq,risk]
  have a := tail_ratio T k (T^5) (T^5/4^(2*k)) (4^T) (by have := p.large; omega)
    p.hk p.hi (Nat.mul_div_le _ _)
  have u : 127*(n+1)*ys.length ≤
      256*(margin n*(4^T*T^5 - 4^(k-1)*(T^5/4^(2*k)*4^T))) := by
    rw [size]
    calc
      _ = (n+1)*(127*(T^5*4^T)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (show n+1 ≤ 2*margin n by unfold margin; omega) a
      _ = _ := by rw [show 256 = 2*128 from rfl]; ac_rfl
  have d := rs_diff ys (fixedLoss xs π) (Q predict x xs) 1
  simp only [div_one] at d
  rw [real_k p,d]
  apply convert_rate p
  rw [eq]
  omega

end C12.Matrix.Stored

namespace C12.Regret
open MeasureTheory C12.Matrix

theorem stored_labels {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Nat) (ht : start ≤ T) (rule : Learner Ω) (hr : Admissible rule) :
    ∃ (x : Nat → X) (y : X → Bool), Function.Injective x ∧
      lower T ≤ ∫ ω, single T (rule ω) (x,y ∘ x) ∂μ := by
  obtain ⟨x,inj,ys,ne,avg⟩ := Stored.distinct_average T ht
  obtain ⟨v,_,h⟩ := extract_mean μ ys ne (fun y ω ↦ single T (rule ω) (x,y))
    (fun y ↦ single_int μ T rule hr (x,y)) (lower T)
    (fun ω ↦ avg (rule ω ((List.range T).map x)))
  refine ⟨x,v ∘ Function.invFun x,inj,?_⟩
  have eq : (v ∘ Function.invFun x) ∘ x = v :=
    funext (fun j ↦ congrArg v (Function.leftInverse_invFun inj j))
  rwa [eq]

end C12.Regret
