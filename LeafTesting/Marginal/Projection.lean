import LeafTesting.Marginal.MarginalValue
namespace C12.Marginal
open C12.Matrix Params Indexed Dim

private theorem project_hits {N : Nat} (hn : start ≤ N) (x : Nat → X)
    (i : Nat) (hi : i ∈ rows N) (s : List Nat) :
    hits (predict (target hn i) ∘ x) s =
      hits (tables N i) ((s.filter fun p ↦ decide ((x p).val.1 = N)).map fun p ↦ (x p).val.2) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have e : predict (target hn i) (x p) =
        (if N = (x p).val.1 then tables N i (x p).val.2 else false) := by
      simp [predict, target, hi, evaluate, family, Dim.block]
    by_cases b : (x p).val.1 = N
    · cases c : tables N i (x p).val.2 <;>
        simp [hits,e,b,c] at ih ⊢ <;> exact ih
    · simp [hits,e,b,Ne.symm b] at ih ⊢
      exact ih

theorem projected {N k n T : Nat} (hn : start ≤ N) (q : Qualifies N k n (tables N))
    (x : Nat → X) (inj : ∀ a < T, ∀ b < T, (x a).val.1 = N → x a = x b → a = b)
    (s : List Nat) (len : s.length ≤ n) (nd : s.Nodup) (sub : s ⊆ List.range T) :
    4^(2*k)*rowTail (rows N) (fun _ => 1) (fun i => predict (target hn i) ∘ x) k s ≤ N^5 := by
  let ps := s.filter fun p ↦ decide ((x p).val.1 = N)
  let cs := ps.map fun p ↦ (x p).val.2
  have mem {p : Nat} (h : p ∈ ps) : p < T ∧ (x p).val.1 = N := by
    obtain ⟨a,b⟩ := List.mem_filter.mp h
    exact ⟨List.mem_range.mp (sub a),of_decide_eq_true b⟩
  have ns : cs.Nodup := by
    apply List.Nodup.map_on _ (nd.filter _)
    intro a ha b hb eq
    exact inj a (mem ha).1 b (mem hb).1 (mem ha).2
      (Subtype.ext (Prod.ext ((mem ha).2.trans (mem hb).2.symm) eq))
  have ls : cs.length ≤ n := by
    unfold cs ps
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans len
  have ss : cs ⊆ cols N := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    apply (mem_indices _ _).mpr
    have h : 1 ≤ (x p).val.2 ∧ (x p).val.2 ≤ (x p).val.1^3 := (x p).property.2
    rwa [(mem hp).2] at h
  apply Nat.le_trans _ (q.tail cs ls ns ss)
  apply Nat.mul_le_mul_left
  apply weighted_mono
  intro i hi
  simp [indicator,project_hits hn x i hi s,cs,ps]

end C12.Marginal
