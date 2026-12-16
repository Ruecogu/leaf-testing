import LeafTesting.Construction.BernoulliTable
import LeafTesting.Construction.IndexDensity
import LeafTesting.Construction.IndexRect
import LeafTesting.Construction.IndexTail
namespace C12.Matrix.Ber
open Original Params Indexed Sampling Dim

abbrev Grid (T : ℕ) := Fin (T^5) → Fin (T^3) → Bool
def extend {T : ℕ} (x : Grid T) : Mat := fun i j =>
  if hi : 1 ≤ i ∧ i ≤ T^5 then
    if hj : 1 ≤ j ∧ j ≤ T^3 then x ⟨i-1,by omega⟩ ⟨j-1,by omega⟩ else false
  else false

theorem extend_at {T : ℕ} (x : Grid T) (i : Fin (T^5)) (j : Fin (T^3)) :
    extend x (i.val+1) (j.val+1) = x i j := by simp [extend]

structure PaperOK (T k n : ℕ) (A : Mat) : Prop where
  density : ∀ i ∈ rows T, 3*n*(cols T).length ≤ 4*T*hits (A i) (cols T)
  tail : ∀ s : List ℕ, s.length ≤ n → s.Nodup → s ⊆ cols T →
    4^(2*k)*rowTail (rows T) (fun _ => 1) A k s ≤ T^5
  forbidden : ∀ u v : List ℕ, u.Nodup → u.length = 32 → v.Nodup → v.length = 16 →
    u ⊆ rows T → v ⊆ cols T → (∀ i ∈ u, ∀ j ∈ v, A i j = true) → False

def Witness (T : ℕ) (A : Mat) : Prop :=
  let k := ⌈Real.logb 4 (T:ℝ)⌉₊
  let p := Real.sqrt ((k:ℝ)/T)/16
  let n := ⌊p*T⌋₊
  ∃ (lo : 0 ≤ p) (hi : p ≤ 1) (x : Grid T),
    0 < (Original.iid (Original.iid (coin p lo hi) (T^3)) (T^5)).w x ∧
    A = extend x ∧ ¬ sparse p x ∧ ¬ heavy k n (1/4^(2*k)) x ∧ ¬ Original.rect x

theorem available (T : ℕ) (ht : start ≤ T) : ∃ A, Witness T A := by
  obtain ⟨lo,hi,_,_,_,x,pos,a,b,c⟩ := bernoulli_table T ht
  exact ⟨extend x,lo,hi,x,pos,rfl,a,b,c⟩

noncomputable def tables : Table := fun T =>
  if ht : start ≤ T then Classical.choose (available T ht) else fun _ _ => false

theorem witness (T : ℕ) (ht : start ≤ T) : Witness T (tables T) := by
  rw [tables,dite_eq_left ht]
  exact Classical.choose_spec (available T ht)

theorem exact_table (T : ℕ) (ht : start ≤ T) :
    let k := ⌈Real.logb 4 (T:ℝ)⌉₊
    let p := Real.sqrt ((k:ℝ)/T)/16
    let n := ⌊p*T⌋₊
    Ready T k n ∧ Huge T ∧ PaperOK T k n (tables T) ∧
      ∀ i ∈ rows T, 3*p*(T:ℝ)^3/4 ≤ hits (tables T i) (cols T) := by
  intro k p n
  obtain ⟨_,_,x,_,eq,a,b,c⟩ := witness T ht
  obtain ⟨r,_,_,_,_,fl,_⟩ := trial_params T ht
  rw [eq]
  have den := index_density p fl x _ (extend_at x) a
  exact ⟨r,(show Huge T by unfold Huge; exact le_trans (by decide : (256*(4096*4096))^2 ≤ start) ht),
    ⟨fun i h => (den i h).2,index_tail x _ (extend_at x) b,index_rect x _ (extend_at x) c⟩,
    fun i h => (den i h).1⟩

theorem selected (T : ℕ) (ht : start ≤ T) :
    ∃ k n, Ready T k n ∧ Huge T ∧ PaperOK T k n (tables T) := by
  obtain ⟨r,b,q,_⟩ := exact_table T ht
  exact ⟨_,_,r,b,q⟩
end C12.Matrix.Ber
