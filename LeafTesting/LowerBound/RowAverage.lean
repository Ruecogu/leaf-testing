import LeafTesting.Construction.FiniteClass

namespace C12.Matrix
open Sampling Params Adaptive Protocol

def aggregate (T : Nat) (f : Nat → List Nat → Env → Nat) :=
  total (rows T) (fun i ↦ total (draws (cols T) T) (fun l ↦
    productSum (List.range T) (fun _ ↦ 0) (f i l)))

noncomputable def bench (T : Nat) (ht : start ≤ T) (i : Nat) (l : List Nat) (e : Env) :=
  Trace.comparator (marks ht i ∘ atPos l) e (List.range T)

noncomputable def cost (T : Nat) (ht : start ≤ T) (rule : List Nat → Policy)
    (i : Nat) (l : List Nat) (e : Env) :=
  Trace.learner (marks ht i ∘ atPos l) e (play (List.range T) (rule l) (marks ht i ∘ atPos l) e)

private theorem agg_swap (T : Nat) (f : Nat → List Nat → Env → Nat) :
    aggregate T f = weighted (draws (cols T) T) (fun _ ↦ 1) (fun l ↦
      weighted (rows T) (fun _ ↦ 1) (fun i ↦ productSum (List.range T) (fun _ ↦ 0) (f i l))) := by
  rw [weighted_swap]
  simp only [aggregate, total, weighted, Nat.one_mul]

theorem row_average {T k n : Nat} (ht : start ≤ T) (p : Ready T k n) (big : Huge T)
    (q : Qualifies T k n (tables T)) (rule : List Nat → Policy) :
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
      exact density q i hi)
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

end C12.Matrix
