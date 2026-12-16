import LeafTesting.Construction.PaperWitness
namespace C12.Matrix.Ber
open Params Sampling Indexed Dim Empirical Protocol Adaptive

theorem no_rect : ValidNoRect start tables := by
  intro T ht u v nu lu nv lv su sv
  obtain ⟨_,_,_,_,q⟩ := selected T ht
  exact q.forbidden u v nu lu nv lv
    (fun i hi ↦ (mem_indices _ _).mpr (su i hi)) (fun j hj ↦ (mem_indices _ _).mpr (sv j hj))

abbrev H := imageClass start tables
noncomputable abbrev predict : H → X → Bool := evaluate start tables

private theorem positive_hits {T k n : ℕ} {A : Mat} (p : Ready T k n)
    (q : PaperOK T k n A) (i : ℕ) (hi : i ∈ rows T) : 0 < hits (A i) (cols T) := by
  have a := q.density i hi
  rw [cols,indices_length] at a
  have tp : 0 < T := by have := p.large; omega
  have np : 0 < n := by have := p.size; have := p.hk; omega
  have sp : 0 < 3*n*T^3 := by positivity
  have b := sp.trans_le a
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,Nat.mul_zero] at b
  exact (lt_irrefl _) b

theorem dimension : ∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d := by
  apply image_dimension no_rect
  obtain ⟨k,n,p,_,q⟩ := selected start (Nat.le_refl _)
  have tp : 0 < start := by have := p.large; omega
  have hi : 1 ≤ 1 ∧ 1 ≤ start^5 := ⟨Nat.le_refl _,Nat.pow_pos tp⟩
  have h := positive_hits p q 1 ((mem_indices _ _).mpr hi)
  unfold hits at h
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
  obtain ⟨m,e⟩ := List.mem_filter.mp hj
  exact ⟨start,1,j,Nat.le_refl _,hi,(mem_indices _ _).mp m,e⟩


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

theorem marks_tail {T k n : Nat} (ht : start ≤ T) (q : PaperOK T k n (tables T))
    (s : List Nat) (len : s.length ≤ n) (nd : s.Nodup) (sub : s ⊆ cols T) :
    4^(2*k)*rowTail (rows T) (fun _ ↦ 1) (marks ht) k s ≤ T^5 := by
  apply Nat.le_trans _ (q.tail s len nd sub)
  apply Nat.mul_le_mul_left
  apply weighted_mono
  intro i hi
  simp [indicator,matches_table ht i hi s sub]


end C12.Matrix.Ber
