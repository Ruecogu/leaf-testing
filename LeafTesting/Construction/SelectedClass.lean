import LeafTesting.Construction.TableExistence
import LeafTesting.LowerBound.FixedBlock
namespace C12.Matrix
open Params Sampling Indexed Dim Empirical Protocol Adaptive

def start : Nat := 4^64

def Suitable (T : Nat) (A : Mat) := ∃ k n, Ready T k n ∧ Huge T ∧ Qualifies T k n A

theorem available (T : Nat) (ht : start ≤ T) : ∃ A, Suitable T A := by
  obtain ⟨k,n,A,q⟩ := lemma_table T ht
  exact ⟨A,k,n,q⟩

noncomputable def tables : Table := fun T ↦
  if ht : start ≤ T then Classical.choose (available T ht) else fun _ _ ↦ false

theorem selected (T : Nat) (ht : start ≤ T) : Suitable T (tables T) := by
  rw [tables,dite_eq_left ht]
  exact Classical.choose_spec (available T ht)

theorem no_rect : ValidNoRect start tables := by
  intro T ht u v nu lu nv lv su sv
  obtain ⟨_,_,_,_,q⟩ := selected T ht
  exact q.forbidden u v nu lu nv lv
    (fun i hi ↦ (mem_indices _ _).mpr (su i hi)) (fun j hj ↦ (mem_indices _ _).mpr (sv j hj))

abbrev X := Subtype (domain start)
abbrev H := imageClass start tables
noncomputable abbrev predict : H → X → Bool := evaluate start tables

theorem dimension : ∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d := by
  apply image_dimension no_rect
  obtain ⟨k,n,p,_,q⟩ := selected start (Nat.le_refl _)
  have tp : 0 < start := by have := p.large; omega
  have hi : 1 ≤ 1 ∧ 1 ≤ start^5 := ⟨Nat.le_refl _,Nat.pow_pos tp⟩
  have h := q.dense 1 ((mem_indices _ _).mpr hi)
  unfold hits at h
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
  obtain ⟨m,e⟩ := List.mem_filter.mp hj
  exact ⟨start,1,j,Nat.le_refl _,hi,(mem_indices _ _).mp m,e⟩

theorem density {T k n : Nat} {A : Mat} (q : Qualifies T k n A) (i : Nat) (hi : i ∈ rows T) :
    3*n*(cols T).length ≤ 4*T*hits (A i) (cols T) := by
  rw [cols,indices_length]
  calc
    _ = 3*T*(n*T^2) := by rw [show T^3 = T^2*T from Nat.pow_succ T 2]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.le_of_lt (q.dense i hi))

theorem fixed_lower {C : Type} {T k n : Nat} (ht : start ≤ T)
    (p : Ready T k n) (big : Huge T) (q : Qualifies T k n (tables T)) :
    ∃ x : Nat → X, ∀ (cs : List C) (cw : C → Nat) (pol : C → Policy),
      0 < weighted cs cw (fun _ ↦ 1) →
      let V := weighted cs cw (fun _ ↦ 1)
      ∃ y : Nat → Bool, Excess 8192 T k V (Q predict x (List.range T) y * V)
        (weighted cs cw (fun c ↦ fixedLoss (List.range T) (pol c) y)) :=
  fixed_block p big start ht tables (cols T) (indices_nd _) (indices_length _)
    (fun _ hj ↦ (mem_indices _ _).mp hj) (rows T) (indices_length _)
    (fun _ hi ↦ (mem_indices _ _).mp hi) (density q)
    (fun s l ns sub ↦ q.tail s l ns (fun j hj ↦ (mem_indices _ _).mpr (sub j hj)))

end C12.Matrix
