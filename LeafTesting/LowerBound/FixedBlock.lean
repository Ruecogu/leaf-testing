import LeafTesting.LowerBound.UniformPool
namespace C12.Sampling
open Params Dim Empirical Columns Protocol Indexed

theorem find_ok (xs : List (List Nat)) (f : List Nat → Bool)
    (pos : 0 < total xs (fun x ↦ if f x then 1 else 0)) : ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp [total] at pos
  | cons a xs ih =>
    cases e : f a with
    | true => exact ⟨a,by simp,e⟩
    | false =>
      simp [total,e] at pos
      obtain ⟨x,hx,h⟩ := ih pos
      exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

theorem fixed_block {C : Type} {T k n : Nat} (p : Ready T k n) (big : Huge T)
    (t : Nat) (hb : t ≤ T) (A : Table)
    (cols : List Nat) (nd : cols.Nodup) (len : cols.length = T^3)
    (validC : ∀ j ∈ cols, 1 ≤ j ∧ j ≤ T^3)
    (is : List Nat) (num : is.length = T^5) (validR : ∀ i ∈ is, 1 ≤ i ∧ i ≤ T^5)
    (density : ∀ i ∈ is, 3*n*cols.length ≤ 4*T*hits (A T i) cols)
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → (∀ j ∈ s, 1 ≤ j ∧ j ≤ T^3) →
      4^(2*k)*rowTail is (fun _ ↦ 1) (A T) k s ≤ T^5) :
    ∃ x : Nat → Subtype (domain t), ∀ (cs : List C) (cw : C → Nat) (pol : C → Policy),
      0 < weighted cs cw (fun _ ↦ 1) →
      let V := weighted cs cw (fun _ ↦ 1)
      ∃ y : Nat → Bool, Excess 8192 T k V (Q (evaluate t A) x (List.range T) y * V)
        (weighted cs cw (fun c ↦ fixedLoss (List.range T) (pol c) y)) := by
  have ht := p.large
  have tp : 0 < T := by omega
  have h := good_half p big cols nd len is num (A T) density
  have mass : 0 < (draws cols T).length := by
    rw [draws_length,len]; exact Nat.pow_pos (Nat.pow_pos tp)
  obtain ⟨l,hl,ok⟩ := find_ok (draws cols T) (okList is (A T) (n/2)) (by omega)
  obtain ⟨distinct,marks⟩ := ok_marks p is (A T) l ok
  have recov := rebuild l
  rw [draw_length cols T l hl] at recov
  let col := fun j ↦ if j < T then atPos l j else 1
  have valid (j : Nat) : 1 ≤ col j ∧ col j ≤ T^3 := by
    unfold col
    split
    next e =>
      apply validC _ (draw_subset cols T l hl _)
      have q := List.mem_map_of_mem (f := atPos l) (List.mem_range.mpr e)
      rwa [recov] at q
    next => exact ⟨Nat.le_refl _,Nat.pow_pos tp⟩
  let x : Nat → Subtype (domain t) := fun j ↦ ⟨(T,col j),hb,valid j⟩
  have eq : (List.range T).map (fun j ↦ (x j).val.2) = l := by
    apply Eq.trans _ recov
    apply List.map_congr_left
    intro j hj
    exact ite_eq_left (List.mem_range.mp hj)
  have wm : weighted is (fun _ ↦ 1) (fun _ ↦ 1) = T^5 := by
    change total is (fun _ ↦ 1*1) = _
    rw [total_const,Nat.mul_one,num]
  refine ⟨x,?_⟩
  intro cs cw pol vp
  exact (good_list p t A hb is (fun _ ↦ 1) (by rw [wm]; exact Nat.pow_pos tp)
    validR (List.range T) (by simp) List.nodup_range x (fun _ _ ↦ rfl)
    (inj_of_map _ _ (by rwa [eq])) cs cw pol vp (by rwa [eq]) (by rwa [wm])).2

end C12.Sampling
