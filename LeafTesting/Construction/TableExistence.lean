import LeafTesting.Construction.Across
import LeafTesting.Construction.DenseRow
import LeafTesting.Construction.RectEvent
import LeafTesting.Construction.UnionBudget
import LeafTesting.Construction.ShortLists
import LeafTesting.Construction.RectLists
import LeafTesting.LowerBound.BlockIndices

namespace C12.Matrix
open Params Sampling Indexed

abbrev cols (T : Nat) := indices (T^3)
abbrev rows (T : Nat) := indices (T^5)

structure Qualifies (T k n : Nat) (A : Mat) : Prop where
  dense : ∀ i ∈ rows T, n*T^2 < hits (A i) (cols T)
  square : ∀ i ∈ rows T, 9*(T*k)*(T^2)^2 ≤ 4096*(hits (A i) (cols T))^2
  tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ cols T →
    4^(2*k)*rowTail (rows T) (fun _ ↦ 1) A k s ≤ T^5
  forbidden : ∀ u v : List Nat, u.Nodup → u.length = 32 → v.Nodup → v.length = 16 →
    u ⊆ rows T → v ⊆ cols T → (∀ i ∈ u, ∀ j ∈ v, A i j = true) → False

theorem table_exists {T k n : Nat} (p : Ready T k n) (big : Huge T) (hk : 64 ≤ k) :
    ∃ A, Qualifies T k n A := by
  let cs := cols T
  let rs := rows T
  have nd : cs.Nodup := indices_nd _
  have nr : rs.Nodup := indices_nd _
  have lc : cs.length = T^3 := indices_length _
  have lr : rs.length = T^5 := indices_length _
  have tp : 0 < T := by have := p.large; omega
  let P := matLaw T n cs rs
  have pos : 0 < P.mass := by
    unfold P matLaw
    rw [mass_iid,row_mass p big]
    exact Nat.pow_pos (Nat.pow_pos tp)
  let f := fun i (A : Mat) ↦ if hits (A i) cs ≤ n*T^2 then 1 else 0
  have fb := quarter P f rs (T^5) (Nat.pow_pos tp) (Nat.le_of_eq lr)
    (dense_row p big cs rs nd nr lc)
  obtain ⟨l,ll,mem⟩ := short_lists p big cs lc
  have gb := quarter P (over T k rs) l (2^(T^3)) (Nat.pow_pos (by decide)) ll (by
    intro s h
    obtain ⟨ns,sub,len⟩ := (mem s).mp h
    exact across p big hk cs rs s nd nr lr ns sub len)
  obtain ⟨pairs,size,pm⟩ := rect_lists cs rs
  rw [lc,lr] at size
  let b := fun z : List Nat × List Nat ↦ fun A ↦ if rect z.1 z.2 A then 1 else 0
  have hb := quarter P b pairs _ (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos tp))
    (Nat.pow_pos (Nat.pow_pos tp))) size (by
      rintro ⟨u,v⟩ h
      obtain ⟨nu,nv,su,sv,lu,lv⟩ := (pm u v).mp h
      exact rect_bound p big hk cs rs u v nd nr nu nv su sv lu lv)
  obtain ⟨A,df,dg,dh⟩ := simultaneous P pos _ _ _ fb gb hb
  have dense (i : Nat) (hi : i ∈ rs) : n*T^2 < hits (A i) cs := by
    have h := no_penalty f rs A df i hi
    simpa [f] using h
  refine ⟨A,dense,fun i hi ↦ density_square p big (dense i hi),?_,?_⟩
  · intro s len ns sub
    have h := no_penalty _ _ _ dg s ((mem s).mpr ⟨ns,sub,len⟩)
    simpa [over] using h
  · intro u v nu lu nv lv su sv all
    have h := no_penalty b pairs A dh (u,v) ((pm u v).mpr ⟨nu,nv,su,sv,lu,lv⟩)
    have e : rect u v A = true := by simpa [rect,List.all_eq_true] using all
    simp [b,e] at h

theorem lemma_table (T : Nat) (ht : 4^64 ≤ T) :
    ∃ k n A, Ready T k n ∧ Huge T ∧ Qualifies T k n A := by
  obtain ⟨k,n,p,b,h⟩ := table_ready T ht
  obtain ⟨A,q⟩ := table_exists p b h
  exact ⟨k,n,A,p,b,q⟩

end C12.Matrix
