import Init

namespace C12.Dim

/-- A true entry instructs the expert to flip the dimension-based choice. -/
def masks : Nat → Nat → List (List Bool)
  | 0, _ => [[]]
  | T+1, 0 => (masks T 0).map (List.cons false)
  | T+1, d+1 =>
    (masks T (d+1)).map (List.cons false) ++ (masks T d).map (List.cons true)

theorem mem_masks (m : List Bool) (T d : Nat) :
    m ∈ masks T d ↔ m.length = T ∧ m.count true ≤ d := by
  induction T generalizing m d with
  | zero => cases m <;> simp [masks]
  | succ T ih =>
    cases m with
    | nil => cases d <;> simp [masks]
    | cons b m => cases d <;> cases b <;> simp [masks, ih]

private theorem cons_nodup (b : Bool) (l : List (List Bool)) (nd : l.Nodup) :
    (l.map (List.cons b)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp nd
    simp [hx, ih hl]

theorem nodup_masks (T d : Nat) : (masks T d).Nodup := by
  induction T generalizing d with
  | zero => simp [masks]
  | succ T ih =>
    cases d with
    | zero => exact cons_nodup false _ (ih 0)
    | succ d =>
      apply List.nodup_append.mpr
      refine ⟨cons_nodup false _ (ih (d+1)), cons_nodup true _ (ih d), ?_⟩
      intro x hx y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      simp

def pascal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | T+1, k+1 => pascal T k + pascal T (k+1)

def binomSum (T : Nat) : Nat → Nat
  | 0 => pascal T 0
  | d+1 => binomSum T d + pascal T (d+1)

theorem binomSum_succ (T d : Nat) :
    binomSum (T+1) (d+1) = binomSum T (d+1) + binomSum T d := by
  induction d with
  | zero => simp [binomSum, pascal, Nat.add_comm]
  | succ d ih =>
    rw [binomSum, ih, pascal]
    simp only [binomSum]
    omega

theorem length_masks (T d : Nat) : (masks T d).length = binomSum T d := by
  induction T generalizing d with
  | zero =>
    induction d with
    | zero => rfl
    | succ d ih => simpa [masks, binomSum, pascal] using ih
  | succ T ih =>
    cases d with
    | zero => simp [masks, ih, binomSum, pascal]
    | succ d => simp [masks, ih, binomSum_succ]

theorem length_masks_le (T d : Nat) : (masks T d).length ≤ 2^T := by
  induction T generalizing d with
  | zero => simp [masks]
  | succ T ih =>
    cases d with
    | zero =>
      simp only [masks, List.length_map, Nat.pow_succ]
      have h := ih 0
      omega
    | succ d =>
      simp only [masks, List.length_map, List.length_append, Nat.pow_succ]
      have a := ih (d+1)
      have b := ih d
      omega

end C12.Dim
