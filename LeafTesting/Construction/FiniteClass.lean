import LeafTesting.Construction.SelectedClass
namespace C12.Matrix
open Params Sampling Indexed Dim Empirical Protocol Adaptive

def point {T : Nat} (ht : start ≤ T) (j : Nat) : X :=
  if h : 1 ≤ j ∧ j ≤ T^3 then ⟨(T,j),ht,h⟩
  else ⟨(T,1),ht,Nat.le_refl _,Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < start) ht)⟩

noncomputable def target {T : Nat} (ht : start ≤ T) (i : Nat) : H :=
  if h : i ∈ rows T then
    ⟨family start tables (some (T,i)),some (T,i),⟨ht,(mem_indices _ _).mp h⟩,rfl⟩
  else ⟨family start tables none,none,True.intro,rfl⟩

noncomputable def marks {T : Nat} (ht : start ≤ T) (i : Nat) :=
  predict (target ht i) ∘ point ht

theorem matches_table {T : Nat} (ht : start ≤ T) (i : Nat) (hi : i ∈ rows T)
    (s : List Nat) (sub : s ⊆ cols T) :
    hits (marks ht i) s = hits (tables T i) s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have hj := (mem_indices j (T^3)).mp (sub (by simp))
    have e : marks ht i j = tables T i j := by
      simp [marks,predict,evaluate,target,hi,point,hj,family,block]
    have a := ih (fun _ h ↦ sub (List.mem_cons_of_mem _ h))
    simp only [hits,List.filter_cons,e] at a ⊢
    split <;> simp [a]

theorem marks_tail {T k n : Nat} (ht : start ≤ T) (q : Qualifies T k n (tables T))
    (s : List Nat) (len : s.length ≤ n) (nd : s.Nodup) (sub : s ⊆ cols T) :
    4^(2*k)*rowTail (rows T) (fun _ ↦ 1) (marks ht) k s ≤ T^5 := by
  apply Nat.le_trans _ (q.tail s len nd sub)
  apply Nat.mul_le_mul_left
  apply weighted_mono
  intro i hi
  simp [indicator,matches_table ht i hi s sub]

def PoolBound (T k : Nat) (ht : start ≤ T) : Prop :=
  ∀ {C : Type} (cs : List C) (cw : C → Nat), 0 < weighted cs cw (fun _ ↦ 1) →
    ∀ rule : List Nat → C → Policy,
    let samples := paired (draws (cols T) T) cs
    let v := fun z : List Nat × C ↦ cw z.2
    let xs := List.range T
    let a : Env := fun _ ↦ 0
    let V := weighted cs cw (fun _ ↦ 1)*(T^3)^T*4^T
    ∃ h : H, Excess 16384 T k V
      (weighted samples v (fun z ↦ productSum xs a
        (fun e ↦ Trace.comparator (predict h ∘ point ht ∘ atPos z.1) e xs)))
      (weighted samples v (fun z ↦ productSum xs a
        (fun e ↦ Trace.learner (predict h ∘ point ht ∘ atPos z.1) e
          (play xs (rule z.1 z.2) (predict h ∘ point ht ∘ atPos z.1) e))))

def FixedBound (T k : Nat) : Prop :=
  ∀ C : Type, ∃ x : Nat → X, ∀ (cs : List C) (cw : C → Nat) (pol : C → Policy),
    0 < weighted cs cw (fun _ ↦ 1) →
    let V := weighted cs cw (fun _ ↦ 1)
    ∃ y : Nat → Bool, Excess 8192 T k V (Q predict x (List.range T) y * V)
      (weighted cs cw (fun c ↦ fixedLoss (List.range T) (pol c) y))

theorem finite_lower (T : Nat) (ht : start ≤ T) :
    ∃ k n, Ready T k n ∧ PoolBound T k ht ∧ FixedBound T k := by
  obtain ⟨k,n,p,big,q⟩ := selected T ht
  refine ⟨k,n,p,?_,fun C ↦ fixed_lower (C := C) ht p big q⟩
  intro C cs cw cp rule
  obtain ⟨i,_,e⟩ := uniform_pool p big (cols T) (indices_nd _) (indices_length _)
    (rows T) (indices_length _) (marks ht) (by
      intro i hi
      rw [matches_table ht i hi _ (fun _ h ↦ h)]
      exact density q i hi) (marks_tail ht q) cs cw cp rule
  exact ⟨target ht i,e⟩

theorem finite_class :
    (∃ f : X → Nat, ∀ x y, f x = f y → x = y) ∧
    (∃ g : H → Nat, ∀ x y, g x = g y → x = y) ∧
    (∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d) ∧
    ∀ T, ∀ ht : start ≤ T, ∃ k n, Ready T k n ∧ PoolBound T k ht ∧ FixedBound T k :=
  ⟨⟨fun x ↦ code x.val,fun _ _ e ↦ encodePoint_inj e⟩,
    ⟨encodeHyp,fun _ _ e ↦ encodeHyp_inj e⟩,dimension,finite_lower⟩

end C12.Matrix
