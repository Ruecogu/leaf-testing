import LeafTesting.LowerBound.PoolTheorem
namespace C12.Matrix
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

theorem fixed_average (T : Nat) (ht : start ≤ T) :
    ∃ x : Nat → X, ∃ ys : List (Nat → Bool), ys ≠ [] ∧ ∀ π : Policy,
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
  let x := point ht ∘ atPos l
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
  refine ⟨x,ys,List.ne_nil_of_length_pos (by rw [size]; positivity),?_⟩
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
    exact Q_le predict x xs (labels (r i) e) (target ht i)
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

end C12.Matrix
