import LeafTesting.LowerBound.SampleBridge
namespace C12.Sampling
open Params Adaptive Protocol Indexed Columns

theorem paired_half {C : Type} (xs : List (List Nat)) (cs : List C) (cw : C → Nat)
    (ok : List Nat → Bool) (half : xs.length ≤ 2*total xs (fun x ↦ if ok x then 1 else 0)) :
    weighted (paired xs cs) (fun z ↦ cw z.2) (fun _ ↦ 1) ≤
    2*weighted (paired xs cs) (fun z ↦ cw z.2) (fun z ↦ if ok z.1 then 1 else 0) := by
  rw [pair_mass xs cs cw (fun _ ↦ 1), pair_mass xs cs cw (fun x ↦ if ok x then 1 else 0),
    total_const, Nat.mul_one, Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ half

theorem uniform_pool {C : Type} {T k n : Nat} (p : Ready T k n) (big : Huge T)
    (cols : List Nat) (nd : cols.Nodup) (len : cols.length = T^3)
    (is : List Nat) (num : is.length = T^5) (rows : Nat → Nat → Bool)
    (density : ∀ i ∈ is, 3*n*cols.length ≤ 4*T*hits (rows i) cols)
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ cols →
      4^(2*k)*rowTail is (fun _ ↦ 1) rows k s ≤ T^5)
    (cs : List C) (cw : C → Nat) (cp : 0 < weighted cs cw (fun _ ↦ 1))
    (rule : List Nat → C → Policy) :
    let samples := paired (draws cols T) cs
    let v := fun z : List Nat × C ↦ cw z.2
    let xs := List.range T
    let a : Env := fun _ ↦ 0
    let V := weighted cs cw (fun _ ↦ 1)*(T^3)^T*4^T
    ∃ i ∈ is, Excess 16384 T k V
      (weighted samples v (fun z ↦ productSum xs a
        (fun e ↦ Trace.comparator (rows i ∘ atPos z.1) e xs)))
      (weighted samples v (fun z ↦ productSum xs a
        (fun e ↦ Trace.learner (rows i ∘ atPos z.1) e
          (play xs (rule z.1 z.2) (rows i ∘ atPos z.1) e)))) := by
  let w := fun _ : Nat ↦ 1
  let samples := paired (draws cols T) cs
  let v := fun z : List Nat × C ↦ cw z.2
  let ok := okList is rows (n/2)
  have ht := p.large
  have tp : 0 < T := by omega
  have mass : weighted samples v (fun _ ↦ 1) = weighted cs cw (fun _ ↦ 1)*(T^3)^T := by
    unfold samples v
    rw [pair_mass _ _ _ (fun _ ↦ 1),total_const,Nat.mul_one,draws_length,len]
  have wm : weighted is w (fun _ ↦ 1) = T^5 := by
    change total is (fun _ ↦ 1*1) = _
    rw [total_const,Nat.mul_one,num]
  have pos : 0 < weighted is w (fun _ ↦ 1) := by rw [wm]; exact Nat.pow_pos tp
  have vp : 0 < weighted samples v (fun _ ↦ 1) := by
    rw [mass]; exact Nat.mul_pos cp (Nat.pow_pos (Nat.pow_pos tp))
  have mem (z : List Nat × C) (hz : z ∈ samples) : z.1 ∈ draws cols T := by
    obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact hl
  have recov (z : List Nat × C) (hz : z ∈ samples) :
      (List.range T).map (atPos z.1) = z.1 := by
    have a := rebuild z.1
    rwa [draw_length cols T z.1 (mem z hz)] at a
  have half := paired_half (draws cols T) cs cw ok (good_half p big cols nd len is num rows density)
  obtain ⟨_,i,hi,_,b⟩ := finite_pool_constant p is w pos samples v vp
    (List.range T) List.nodup_range (by simp) (fun _ ↦ 0) atPos rows rule ok half (by
      intro z hz ho j hj
      have h := (ok_marks p is rows z.1 ho).2 j hj
      rw [← recov z hz] at h
      simpa only [hits,List.filter_map,List.length_map] using h) (by
      intro z hz ho s l ns sub
      rw [projected_tail,wm]
      have distinct := (ok_marks p is rows z.1 ho).1
      have inj := inj_of_map (List.range T) (atPos z.1) (by rwa [recov z hz])
      apply tail _ (by simpa) (project_nd _ _ inj s ns sub)
      intro j hj
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
      apply draw_subset cols T _ (mem z hz)
      have h := List.mem_map_of_mem (f := atPos z.1) (sub hq)
      rwa [recov z hz] at h)
  rw [mass] at b
  exact ⟨i,hi,b⟩

end C12.Sampling
