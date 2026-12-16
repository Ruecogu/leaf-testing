import LeafTesting.Construction.MatrixModel

namespace C12.Matrix
open Params Sampling

private def expand (cs : List Nat) (x : List Nat) : List (List Nat) :=
  x :: cs.map (fun j ↦ j::x)

private def short (cs : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (short cs n).flatMap (expand cs)

private theorem expand_len (cs : List Nat) (l : List (List Nat)) :
    (l.flatMap (expand cs)).length = l.length * (cs.length + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [expand, Nat.succ_mul, Nat.add_comm]

private theorem short_len (cs : List Nat) (n : Nat) :
    (short cs n).length = (cs.length + 1)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [short, expand_len, ih, Nat.pow_succ]

private theorem short_mem (cs : List Nat) (n : Nat) (s : List Nat) :
    s ∈ short cs n ↔ s ⊆ cs ∧ s.length ≤ n := by
  induction n generalizing s with
  | zero => cases s <;> simp [short]
  | succ n ih =>
    rw [short, List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,hs⟩
      obtain ⟨sub,len⟩ := (ih x).mp hx
      rcases List.mem_cons.mp hs with rfl | he
      · exact ⟨sub, Nat.le_succ_of_le len⟩
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
        exact ⟨List.cons_subset.mpr ⟨hj,sub⟩, Nat.succ_le_succ len⟩
    · rintro ⟨sub,len⟩
      cases s with
      | nil => exact ⟨[], (ih []).mpr ⟨sub, Nat.zero_le _⟩, List.mem_cons_self⟩
      | cons j s =>
        obtain ⟨hj,hs⟩ := List.cons_subset.mp sub
        exact ⟨s,(ih s).mpr ⟨hs, Nat.le_of_succ_le_succ len⟩,
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩)⟩

theorem short_lists {T k n : Nat} (p : Ready T k n) (big : Huge T)
    (cs : List Nat) (len : cs.length = T^3) :
    ∃ l : List (List Nat), l.length ≤ 2^(T^3) ∧ ∀ s, s ∈ l ↔ s.Nodup ∧ s ⊆ cs ∧ s.length ≤ n := by
  refine ⟨(short cs n).filter (fun s ↦ decide s.Nodup), ?_, ?_⟩
  · refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [short_len, len]
    have nt := (sizes p big).2.2
    have tt : T*3 ≤ T^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 3 ≤ 4^12) p.large)
    have h : T^3+1 ≤ 2^(T^2) := by
      have l := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := T)) (by decide : 3 ≠ 0)
      rw [← Nat.pow_mul] at l
      exact Nat.le_trans l (Nat.pow_le_pow_right (by decide) tt)
    refine Nat.le_trans (Nat.pow_le_pow_left h n) ?_
    rw [← Nat.pow_mul, show T^3 = T^2*T from Nat.pow_succ T 2]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  · intro s
    simp only [List.mem_filter, decide_eq_true_eq, short_mem]
    exact and_comm

end C12.Matrix
