import LeafTesting.LowerBound.DLossMean
namespace C12.Elim
open Protocol Adaptive

/-- Restrict both the probes and their positive feedback to one group. -/
def probeWeight (w : ℕ → ℕ) (l : History) := ((probePositions l).map w).sum

def noisePos (w : ℕ → ℕ) (e : Env) (j : ℕ) := if e j == 3 then w j else 0

theorem weighted_positive (xs : List ℕ) (nd : xs.Nodup) (π : Policy) (r : Rule) (w : ℕ → ℕ) :
    4 * productSum xs (fun _ ↦ 0) (fun e ↦ probeWeight (noisePos w e) (play xs π r e)) =
      productSum xs (fun _ ↦ 0) (fun e ↦ probeWeight w (play xs π r e)) := by
  have ex (e : Env) (f : ℕ → ℕ) := expand xs (probes xs π r e) f
    (Stable.probes_nodup π r e [] xs nd) nd
    (fun _ hp ↦ (execute_exact_once π r e [] xs nd).2 _ |>.mp
      ((Stable.probes_sublist _).subset hp))
  unfold probeWeight
  simp only [probes] at ex
  simp only [ex]
  apply linear
  intro p hp
  let g := fun e : Env ↦ if p ∈ probes xs π r e then w p else 0
  have inv : ∀ e v, g (setNoise e p v) = g e := by
    intro e v
    simp only [g,probes,play,Stable.probe_stable]
  have eq (e : Env) :
      (if p ∈ probes xs π r e then noisePos w e p else 0) =
      (if e p == 3 then g e else 0) := by
    unfold g noisePos
    split <;> split <;> simp_all only
  exact (congrArg (fun f ↦ 4 * productSum xs (fun _ ↦ 0) f) (funext eq)).trans
    (quarter xs _ nd p hp g inv)

variable {α : Type} [DecidableEq α]
def oneValue (x : ℕ → α) (i : α) (p : ℕ) : ℕ := if x p = i then 1 else 0

/-- Until the first zero the group has at most one zero left to spend.
Afterward no surviving candidate can probe any occurrence of the same value. -/
private theorem one_zero (x : ℕ → α) (i : α) (r : Rule) (neg : ∀ p, x p = i → r p = false)
    (cs : List Rule) (agree : ∀ f ∈ cs, ∀ p q, x p = x q → f p = f q)
    (e : Env) (t : ℕ) (h : History) (xs : List ℕ) :
    let obs := execute (policy cs) r e t h xs
    let n := probeWeight (oneValue x i) obs
    let m := probeWeight (noisePos (oneValue x i) e) obs
    n ≤ m+1 ∧ ((∀ f ∈ survivors cs h, ∀ j, x j = i → f j = false) → n ≤ m) := by
  have sub (a : History) : survivors cs a ⊆ cs := by
    induction a with
    | nil => exact List.Subset.refl _
    | cons o a ih =>
      cases o with
      | skip => exact ih
      | probe p y =>
        cases y
        · exact fun _ hf ↦ ih (List.mem_filter.mp hf).1
        · exact ih
  induction t generalizing xs h with
  | zero => simp [execute,probeWeight,probePositions]
  | succ t ih =>
    cases xs with
    | nil => simp [execute,probeWeight,probePositions]
    | cons p xs =>
      simp only [execute,List.cons_ne_nil,↓reduceDIte,policy,List.erase_cons_head]
      split
      next probe =>
        let o := Observation.probe p (r p || e p == 3)
        have u := ih (o::h) xs
        have mono : survivors cs (o::h) ⊆ survivors cs h := by
          unfold o
          cases (r p || e p == 3)
          · exact fun _ hf ↦ (List.mem_filter.mp hf).1
          · exact List.Subset.refl _
        by_cases v : x p = i
        · have z : ∀ f ∈ survivors cs (.probe p false::h), ∀ j, x j = i → f j = false := by
            intro f hf j hj
            obtain ⟨hf,hn⟩ := List.mem_filter.mp hf
            rw [agree f (sub h hf) j p (hj.trans v.symm)]
            simpa using hn
          constructor
          · have rp := neg p v
            cases a : (e p == 3) with
            | true =>
              simpa only [o,rp,a,Bool.false_or,probeWeight,probePositions,List.map_cons,
                List.sum_cons,noisePos,↓reduceIte,Nat.add_assoc, Nat.add_le_add_iff_left] using u.1
            | false =>
              simp only [o,rp,a,Bool.false_or] at u
              have l := u.2 z
              simp only [rp,a,Bool.false_or,probeWeight,probePositions,List.map_cons,
                List.sum_cons,noisePos,oneValue,v,Bool.false_eq_true,↓reduceIte] at l ⊢
              omega
          · intro gone
            obtain ⟨f,hf,yes⟩ := List.any_eq_true.mp probe
            simp [gone f hf p v] at yes
        · have eq : noisePos (oneValue x i) e p = 0 := by simp [noisePos,oneValue,v]
          simp only [probeWeight,probePositions,List.map_cons,List.sum_cons,eq,
            show oneValue x i p = 0 by simp [oneValue,v],Nat.zero_add]
          exact ⟨u.1,fun z ↦ u.2 (fun f hf ↦ z f (mono hf))⟩
      · exact ih _ _

theorem single_input_bound (xs : List ℕ) (nd : xs.Nodup) (x : ℕ → α) (i : α)
    (h : α → Bool) (neg : h i = false) (F : List α) :
    let cs : List Rule := F.map (fun j p ↦ decide (x p = j))
    noiseMean xs (fun e ↦ probeWeight (oneValue x i) (play xs (policy cs) (h ∘ x) e)) ≤ 4/3 := by
  intro cs
  let w := oneValue x i
  let π := policy cs
  let r := h ∘ x
  let a : Env := fun _ ↦ 0
  have same : ∀ f ∈ cs, ∀ p q, x p = x q → f p = f q := by
    intro f hf p q pq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    simp [pq]
  have b := Adaptive.mono xs a (fun e ↦ probeWeight w (play xs π r e))
    (fun e ↦ probeWeight (noisePos w e) (play xs π r e) + 1)
    (fun e ↦ (one_zero x i r (fun p hp ↦ by simp [r,hp,neg]) cs same e xs.length [] xs).1)
  rw [Adaptive.add,productSum_constant] at b
  have u := weighted_positive xs nd π r w
  have z : 3 * productSum xs a (fun e ↦ probeWeight w (play xs π r e)) ≤ 4 * 4^xs.length := by
    have aux (m n v : ℕ) (h₁ : n ≤ m + v*1) (h₂ : 4*m = n) : 3*n ≤ 4*v := by omega
    exact aux _ _ _ b u
  have k := (Nat.cast_le (α := ℝ)).mpr z
  push_cast at k
  change (productSum xs a (fun e ↦ probeWeight w (play xs π r e)) : ℝ) / 4^xs.length ≤ _
  field_simp
  linarith only [k]

end C12.Elim
