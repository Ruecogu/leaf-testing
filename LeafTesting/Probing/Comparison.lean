import Init

namespace C12
inductive Tree (Pos : Type) where
  | stop
  | skip (pos : Pos) (next : Tree Pos)
  | probe (pos : Pos) (zero one : Tree Pos)

/-- Integer mass with denominator 4^h. The tree does not contain the row. -/
def mass {Pos : Type} (row : Pos → Bool) (real : Bool) : Nat → Nat → Nat → Tree Pos → Nat
  | h, _, 0, _ => 4^h
  | 0, _, _+1, _ => 0
  | _+1, 0, _+1, _ => 0
  | _+1, _+1, _+1, .stop => 0
  | h+1, n+1, k+1, .skip _ t => 4 * mass row real h (n+1) (k+1) t
  | h+1, n+1, k+1, .probe p z o =>
      if row p then
        if k = 0 then 4^(h+1)
        else if real then 4 * mass row real h n k o
        else 3 * mass row real h n k z + mass row real h n k o
      else 3 * mass row real h n (k+1) z + mass row real h n (k+1) o

/-- For any finite tree and positive target, actual mass is at most
    4^(k-1) times reference mass. -/
theorem comparison {Pos : Type} (row : Pos → Bool) (h n k : Nat) (t : Tree Pos)
    (hk : 0 < k) : mass row true h n k t ≤ 4^(k-1) * mass row false h n k t := by
  induction h generalizing n k t with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [mass]
  | succ h ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases n with
      | zero => simp [mass]
      | succ n =>
        cases t with
        | stop => simp [mass]
        | skip p t =>
          simp only [mass]
          have q := ih (n+1) (k+1) t (by omega)
          have q' := Nat.mul_le_mul_left 4 q
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using q'
        | probe p z o =>
          cases hr : row p with
          | false =>
            simp only [mass, hr, Bool.false_eq_true, ↓reduceIte]
            have qz := ih n (k+1) z (by omega)
            have qo := ih n (k+1) o (by omega)
            have qz' := Nat.mul_le_mul_left 3 qz
            have q := Nat.add_le_add qz' qo
            simpa [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using q
          | true =>
            cases k with
            | zero => simp [mass, hr]
            | succ k =>
              simp only [mass, hr, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero]
              have qo := ih n (k+1) o (by omega)
              have q := Nat.mul_le_mul_left 4 qo
              have addbound : mass row false h n (k+1) o ≤
                  3 * mass row false h n (k+1) z + mass row false h n (k+1) o := by omega
              have qb := Nat.mul_le_mul_left (4^(k+1)) addbound
              simp only [Nat.succ_sub_one, Nat.pow_succ] at *
              calc
                4 * mass row true h n (k+1) o ≤ (4^k * 4) * mass row false h n (k+1) o := by
                  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using q
                _ ≤ (4^k * 4) * (3 * mass row false h n (k+1) z + mass row false h n (k+1) o) := by
                  exact Nat.mul_le_mul_left _ addbound

end C12


namespace C12

def weighted {α : Type} (xs : List α) (w f : α → Nat) : Nat :=
  (xs.map fun x => w x * f x).sum

theorem weighted_mono {α : Type} (xs : List α) (w f g : α → Nat)
    (bound : ∀ x ∈ xs, f x ≤ g x) : weighted xs w f ≤ weighted xs w g := by
  induction xs with
  | nil => simp [weighted]
  | cons a xs ih =>
    simp only [weighted, List.map_cons, List.sum_cons]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_left _ (bound a (by simp))
    · apply ih
      intro x hx
      exact bound x (by simp [hx])

theorem weighted_scale {α : Type} (xs : List α) (w f : α → Nat) (c : Nat) :
    weighted xs w (fun x => c * f x) = c * weighted xs w f := by
  induction xs with
  | nil => simp [weighted]
  | cons a xs ih =>
    simp only [weighted, List.map_cons, List.sum_cons] at *
    rw [Nat.mul_add, ← ih]
    simp [Nat.mul_left_comm]

theorem rows_comparison {Pos : Type} (rows : List (Pos → Bool))
    (weight : (Pos → Bool) → Nat) (h n k : Nat) (t : Tree Pos) (hk : 0 < k) :
    weighted rows weight (fun row => mass row true h n k t) ≤
      4^(k-1) * weighted rows weight (fun row => mass row false h n k t) := by
  have q := weighted_mono rows weight (fun row => mass row true h n k t)
    (fun row => 4^(k-1) * mass row false h n k t)
    (by intro row _; exact comparison row h n k t hk)
  simpa only [weighted_scale] using q

theorem mixtures_comparison {Pos : Type} (row : Pos → Bool)
    (trees : List (Tree Pos)) (weight : Tree Pos → Nat) (h n k : Nat) (hk : 0 < k) :
    weighted trees weight (fun t => mass row true h n k t) ≤
      4^(k-1) * weighted trees weight (fun t => mass row false h n k t) := by
  have q := weighted_mono trees weight (fun t => mass row true h n k t)
    (fun t => 4^(k-1) * mass row false h n k t)
    (by intro t _; exact comparison row h n k t hk)
  simpa only [weighted_scale] using q

end C12

namespace C12
/-- Reference transcript outcomes. A leaf stores its integer probability
mass and the chronological probe positions. No hidden row is consulted. -/
def outcomes {Pos : Type} : Nat → Nat → Tree Pos → List (Nat × List Pos)
  | 0, _, _ => [(1, [])]
  | h+1, 0, _ => [(4^(h+1), [])]
  | h+1, _+1, .stop => [(4^(h+1), [])]
  | h+1, n+1, .skip _ t =>
      (outcomes h (n+1) t).map fun (w, s) => (4*w, s)
  | h+1, n+1, .probe p z o =>
      ((outcomes h n z).map fun (w, s) => (3*w, p::s)) ++
      ((outcomes h n o).map fun (w, s) => (w, p::s))

def hits {Pos : Type} (row : Pos → Bool) (s : List Pos) : Nat :=
  (s.filter row).length

def referenceEvent {Pos : Type} (row : Pos → Bool) (k : Nat)
    (out : List (Nat × List Pos)) : Nat :=
  (out.map fun (w, s) => if k ≤ hits row s then w else 0).sum

def exampleTree : Tree Nat :=
  .probe 0 .stop (.probe 1 .stop .stop)
def markedTwo (p : Nat) : Bool := p < 2

theorem tight_actual : mass markedTwo true 2 2 2 exampleTree = 16 := by decide
theorem tight_reference : mass markedTwo false 2 2 2 exampleTree = 4 := by decide
theorem tight_outcomes : referenceEvent markedTwo 2 (outcomes 2 2 exampleTree) = 4 := by decide
theorem empty_row : mass (fun _ : Nat => false) true 2 2 1 exampleTree = 0 := by decide
end C12


namespace C12
theorem weighted_zero {α : Type} (xs : List α) (w : α → Nat) :
    weighted xs w (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [weighted] at *; exact ih

theorem weighted_add {α : Type} (xs : List α) (w f g : α → Nat) :
    weighted xs w (fun x => f x + g x) = weighted xs w f + weighted xs w g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [weighted, List.map_cons, List.sum_cons] at *
    rw [Nat.mul_add, ih]
    omega

theorem weighted_swap {α β : Type} (xs : List α) (ys : List β)
    (a : α → Nat) (b : β → Nat) (f : α → β → Nat) :
    weighted xs a (fun x => weighted ys b (fun y => f x y)) =
    weighted ys b (fun y => weighted xs a (fun x => f x y)) := by
  induction xs with
  | nil => simp only [weighted, List.map_nil, List.sum_nil]; exact (weighted_zero ys b).symm
  | cons x xs ih =>
    have eqfun : (fun y => weighted (x::xs) a (fun z => f z y)) =
        (fun y => a x * f x y + weighted xs a (fun z => f z y)) := by
      funext y
      simp [weighted]
    rw [eqfun, weighted_add, ← ih]
    simp only [weighted, List.map_cons, List.sum_cons]
    have scale := weighted_scale ys b (fun y => f x y) (a x)
    simp only [weighted] at scale
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using scale.symm
end C12


namespace C12
theorem weighted_const {α : Type} (xs : List α) (w : α → Nat) (c : Nat) :
    weighted xs w (fun _ => c) = c * weighted xs w (fun _ => 1) := by
  simpa using weighted_scale xs w (fun _ => 1) c

/-- A per-output prior cap bounds its reference average; no likelihood
comparison or semantic equivalence is assumed in this statement. -/
theorem prior_cap {α β : Type} (rows : List α) (paths : List β)
    (prior : α → Nat) (pathWeight : β → Nat) (event : α → β → Nat)
    (cap : Nat) (hc : ∀ p ∈ paths, weighted rows prior (fun r => event r p) ≤ cap) :
    weighted rows prior (fun r => weighted paths pathWeight (fun p => event r p)) ≤
      cap * weighted paths pathWeight (fun _ => 1) := by
  rw [weighted_swap]
  have q := weighted_mono paths pathWeight
    (fun p => weighted rows prior (fun r => event r p)) (fun _ => cap) hc
  rw [weighted_const] at q
  exact q
end C12



namespace C12
@[simp] theorem event_nil {Pos : Type} (row : Pos → Bool) (k : Nat) :
    referenceEvent row k [] = 0 := rfl

@[simp] theorem event_cons {Pos : Type} (row : Pos → Bool) (k : Nat)
    (w : Nat) (s : List Pos) (xs : List (Nat × List Pos)) :
    referenceEvent row k ((w,s)::xs) =
      (if k ≤ hits row s then w else 0) + referenceEvent row k xs := rfl

theorem event_append {Pos : Type} (row : Pos → Bool) (k : Nat)
    (xs ys : List (Nat × List Pos)) :
    referenceEvent row k (xs ++ ys) = referenceEvent row k xs + referenceEvent row k ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => rcases x with ⟨w,s⟩; simp [ih, Nat.add_assoc]

theorem event_scale {Pos : Type} (row : Pos → Bool) (k c : Nat)
    (xs : List (Nat × List Pos)) :
    referenceEvent row k (xs.map fun (w,s) => (c*w,s)) = c * referenceEvent row k xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨w,s⟩
    simp only [List.map_cons, event_cons, ih, Nat.mul_add]
    split <;> simp_all

theorem event_prepend {Pos : Type} (row : Pos → Bool) (p : Pos) (k c : Nat)
    (xs : List (Nat × List Pos)) :
    referenceEvent row (k+1) (xs.map fun (w,s) => (c*w,p::s)) =
      c * referenceEvent row (if row p then k else k+1) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨w,s⟩
    simp only [List.map_cons, event_cons, ih, Nat.mul_add]
    cases hp : row p <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, hits, List.filter_cons, List.length_cons] <;> simp <;> split <;> simp_all

end C12


namespace C12
theorem event_zero_prepend {Pos : Type} (row : Pos → Bool) (p : Pos) (c : Nat)
    (xs : List (Nat × List Pos)) :
    referenceEvent row 0 (xs.map fun (w,s) => (c*w,p::s)) =
      c * referenceEvent row 0 xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨w,s⟩
    simp [ih, Nat.mul_add]

theorem event_zero_prepend_one {Pos : Type} (row : Pos → Bool) (p : Pos)
    (xs : List (Nat × List Pos)) :
    referenceEvent row 0 (xs.map fun (w,s) => (w,p::s)) = referenceEvent row 0 xs := by
  simpa using event_zero_prepend row p 1 xs

theorem outcomes_normalized {Pos : Type} (row : Pos → Bool) (h n : Nat) (t : Tree Pos) :
    referenceEvent row 0 (outcomes h n t) = 4^h := by
  induction h generalizing n t with
  | zero => simp [outcomes]
  | succ h ih =>
    cases n with
    | zero => simp [outcomes]
    | succ n =>
      cases t with
      | stop => simp [outcomes]
      | skip p t =>
        change referenceEvent row 0 ((outcomes h (n+1) t).map (fun (w,s) => (4*w,s))) = _
        rw [event_scale, ih, Nat.pow_succ]
        omega
      | probe p z o =>
        change referenceEvent row 0 (((outcomes h n z).map (fun (w,s) => (3*w,p::s))) ++
          ((outcomes h n o).map (fun (w,s) => (w,p::s)))) = _
        rw [event_append, event_zero_prepend, event_zero_prepend_one, ih, ih, Nat.pow_succ]
        omega
end C12



namespace C12
theorem event_prepend_one {Pos : Type} (row : Pos → Bool) (p : Pos) (k : Nat)
    (xs : List (Nat × List Pos)) :
    referenceEvent row (k+1) (xs.map fun (w,s) => (w,p::s)) =
      referenceEvent row (if row p then k else k+1) xs := by
  simpa using event_prepend row p k 1 xs

theorem reference_equivalence {Pos : Type} (row : Pos → Bool) (h n k : Nat) (t : Tree Pos) :
    referenceEvent row k (outcomes h n t) = mass row false h n k t := by
  induction h generalizing n k t with
  | zero =>
    cases k <;> simp [outcomes, mass, hits]
  | succ h ih =>
    cases k with
    | zero => simpa [mass] using outcomes_normalized row (h+1) n t
    | succ k =>
      cases n with
      | zero => simp [outcomes, mass, hits]
      | succ n =>
        cases t with
        | stop => simp [outcomes, mass, hits]
        | skip p t =>
          change referenceEvent row (k+1) ((outcomes h (n+1) t).map (fun (w,s) => (4*w,s))) = _
          rw [event_scale, ih]
          rfl
        | probe p z o =>
          change referenceEvent row (k+1) (((outcomes h n z).map (fun (w,s) => (3*w,p::s))) ++
            ((outcomes h n o).map (fun (w,s) => (w,p::s)))) = _
          rw [event_append, event_prepend, event_prepend_one]
          cases hp : row p with
          | false => simp [hp, ih, mass]
          | true =>
            cases k with
            | zero => simp [hp, outcomes_normalized, mass, Nat.pow_succ]; omega
            | succ k => simp [hp, ih, mass]
end C12

namespace C12
theorem outcomes_length {Pos : Type} (h n : Nat) (t : Tree Pos) (w : Nat) (s : List Pos)
    (mem : (w,s) ∈ outcomes h n t) : s.length ≤ n := by
  induction h generalizing n t w s with
  | zero => simp [outcomes] at mem; rw [mem.2]; simp
  | succ h ih =>
    cases n with
    | zero => simp [outcomes] at mem; rw [mem.2]; simp
    | succ n =>
      cases t with
      | stop => simp [outcomes] at mem; rw [mem.2]; simp
      | skip p t =>
        simp only [outcomes, List.mem_map] at mem
        obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨_, rfl⟩ := heq
        exact ih (n+1) t v u hu
      | probe p z o =>
        simp only [outcomes, List.mem_append, List.mem_map] at mem
        rcases mem with mem | mem
        · obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
          simp only [Prod.mk.injEq] at heq
          obtain ⟨_, rfl⟩ := heq
          simp only [List.length_cons]
          have q := ih n z v u hu
          omega
        · obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
          simp only [Prod.mk.injEq] at heq
          obtain ⟨_, rfl⟩ := heq
          simp only [List.length_cons]
          have q := ih n o v u hu
          omega
end C12


namespace C12
/-- No position, including a skipped position, may be selected twice. -/
def FreshTree {Pos : Type} (used : List Pos) : Tree Pos → Prop
  | .stop => True
  | .skip p t => p ∉ used ∧ FreshTree (p::used) t
  | .probe p z o => p ∉ used ∧ FreshTree (p::used) z ∧ FreshTree (p::used) o

theorem outcomes_fresh {Pos : Type} (h n : Nat) (t : Tree Pos) (used : List Pos)
    (valid : FreshTree used t) (w : Nat) (s : List Pos) (mem : (w,s) ∈ outcomes h n t) :
    s.Nodup ∧ ∀ p ∈ s, p ∉ used := by
  induction h generalizing n t used w s with
  | zero => simp [outcomes] at mem; rw [mem.2]; simp
  | succ h ih =>
    cases n with
    | zero => simp [outcomes] at mem; rw [mem.2]; simp
    | succ n =>
      cases t with
      | stop => simp [outcomes] at mem; rw [mem.2]; simp
      | skip p t =>
        simp only [FreshTree] at valid
        simp only [outcomes, List.mem_map] at mem
        obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨_, rfl⟩ := heq
        obtain ⟨nd, dis⟩ := ih (n+1) t (p::used) valid.2 v u hu
        refine ⟨nd, ?_⟩
        intro q hq hused
        exact dis q hq (List.mem_cons_of_mem p hused)
      | probe p z o =>
        simp only [FreshTree] at valid
        simp only [outcomes, List.mem_append, List.mem_map] at mem
        rcases mem with mem | mem
        · obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
          simp only [Prod.mk.injEq] at heq
          obtain ⟨_, rfl⟩ := heq
          obtain ⟨nd, dis⟩ := ih n z (p::used) valid.2.1 v u hu
          refine ⟨List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
          · intro hp; exact dis p hp (by simp)
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact valid.1
            · intro hm; exact dis q hq (List.mem_cons_of_mem p hm)
        · obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
          simp only [Prod.mk.injEq] at heq
          obtain ⟨_, rfl⟩ := heq
          obtain ⟨nd, dis⟩ := ih n o (p::used) valid.2.2 v u hu
          refine ⟨List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
          · intro hp; exact dis p hp (by simp)
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact valid.1
            · intro hm; exact dis q hq (List.mem_cons_of_mem p hm)
end C12

namespace C12
def indicator {Pos : Type} (row : Pos → Bool) (k : Nat) (s : List Pos) : Nat :=
  if k ≤ hits row s then 1 else 0

theorem event_as_weighted {Pos : Type} (row : Pos → Bool) (k : Nat)
    (xs : List (Nat × List Pos)) :
    referenceEvent row k xs = weighted xs Prod.fst (fun x => indicator row k x.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨w,s⟩
    simp only [event_cons, weighted, List.map_cons, List.sum_cons] at *
    rw [ih]
    simp only [indicator]
    split <;> simp

theorem outcomes_weight {Pos : Type} (row : Pos → Bool) (h n : Nat) (t : Tree Pos) :
    weighted (outcomes h n t) Prod.fst (fun _ => 1) = 4^h := by
  have q := outcomes_normalized row h n t
  rw [event_as_weighted] at q
  simpa [indicator] using q

/-- cap is a uniform prior-weighted intersection tail for every probe list
of size at most n with no repeated position. -/
theorem finite_prior_bound {Pos : Type} (rows : List (Pos → Bool))
    (prior : (Pos → Bool) → Nat) (h n k cap : Nat) (t : Tree Pos)
    (valid : FreshTree [] t) (hk : 0 < k)
    (tail : ∀ s : List Pos, s.length ≤ n → s.Nodup →
      weighted rows prior (fun row => indicator row k s) ≤ cap) :
    weighted rows prior (fun row => mass row true h n k t) ≤ 4^(k-1) * (cap * 4^h) := by
  have q := rows_comparison rows prior h n k t hk
  have r := prior_cap rows (outcomes h n t) prior Prod.fst
    (fun row x => indicator row k x.2) cap (by
      intro p hp
      rcases p with ⟨w,s⟩
      exact tail s (outcomes_length h n t w s hp) (outcomes_fresh h n t [] valid w s hp).1)
  have e : weighted rows prior (fun row => mass row false h n k t) =
      weighted rows prior (fun row => weighted (outcomes h n t) Prod.fst
        (fun x => indicator row k x.2)) := by
    congr 1
    funext row
    rw [← reference_equivalence, event_as_weighted]
  rw [e] at q
  have ow : weighted (outcomes h n t) Prod.fst (fun _ => 1) = 4^h := by
    exact outcomes_weight (fun _ => false) h n t
  rw [ow] at r
  exact Nat.le_trans q (Nat.mul_le_mul_left _ r)
end C12

namespace C12
/-- Full-horizon actual feedback enumeration; zero-weight branches are kept. -/
def actualOutcomes {Pos : Type} (row : Pos → Bool) : Nat → Nat → Tree Pos → List (Nat × List Pos)
  | 0, _, _ => [(1, [])]
  | h+1, 0, _ => [(4^(h+1), [])]
  | h+1, _+1, .stop => [(4^(h+1), [])]
  | h+1, n+1, .skip _ t =>
      (actualOutcomes row h (n+1) t).map fun (w,s) => (4*w,s)
  | h+1, n+1, .probe p z o =>
      ((actualOutcomes row h n z).map fun (w,s) => ((if row p then 0 else 3)*w,p::s)) ++
      ((actualOutcomes row h n o).map fun (w,s) => ((if row p then 4 else 1)*w,p::s))

theorem actual_normalized {Pos : Type} (row : Pos → Bool) (h n : Nat) (t : Tree Pos) :
    referenceEvent row 0 (actualOutcomes row h n t) = 4^h := by
  induction h generalizing n t with
  | zero => simp [actualOutcomes]
  | succ h ih =>
    cases n with
    | zero => simp [actualOutcomes]
    | succ n =>
      cases t with
      | stop => simp [actualOutcomes]
      | skip p t =>
        change referenceEvent row 0 ((actualOutcomes row h (n+1) t).map (fun (w,s) => (4*w,s))) = _
        rw [event_scale, ih, Nat.pow_succ]
        omega
      | probe p z o =>
        change referenceEvent row 0 (((actualOutcomes row h n z).map (fun (w,s) => ((if row p then 0 else 3)*w,p::s))) ++
          ((actualOutcomes row h n o).map (fun (w,s) => ((if row p then 4 else 1)*w,p::s)))) = _
        rw [event_append, event_zero_prepend, event_zero_prepend, ih, ih, Nat.pow_succ]
        cases hp : row p <;> simp <;> omega
end C12

namespace C12
theorem actual_equivalence {Pos : Type} (row : Pos → Bool) (h n k : Nat) (t : Tree Pos) :
    referenceEvent row k (actualOutcomes row h n t) = mass row true h n k t := by
  induction h generalizing n k t with
  | zero => cases k <;> simp [actualOutcomes, mass, hits]
  | succ h ih =>
    cases k with
    | zero => simpa [mass] using actual_normalized row (h+1) n t
    | succ k =>
      cases n with
      | zero => simp [actualOutcomes, mass, hits]
      | succ n =>
        cases t with
        | stop => simp [actualOutcomes, mass, hits]
        | skip p t =>
          change referenceEvent row (k+1) ((actualOutcomes row h (n+1) t).map (fun (w,s) => (4*w,s))) = _
          rw [event_scale, ih]
          rfl
        | probe p z o =>
          change referenceEvent row (k+1) (((actualOutcomes row h n z).map (fun (w,s) => ((if row p then 0 else 3)*w,p::s))) ++
            ((actualOutcomes row h n o).map (fun (w,s) => ((if row p then 4 else 1)*w,p::s)))) = _
          rw [event_append, event_prepend, event_prepend]
          cases hp : row p with
          | false => simp [hp, ih, mass]
          | true =>
            cases k with
            | zero => simp [hp, actual_normalized, mass, Nat.pow_succ, Nat.mul_comm]
            | succ k => simp [hp, ih, mass]
end C12


namespace C12
theorem finite_actual_prior {Pos : Type} (rows : List (Pos → Bool))
    (prior : (Pos → Bool) → Nat) (h n k cap : Nat) (t : Tree Pos)
    (valid : FreshTree [] t) (hk : 0 < k)
    (tail : ∀ s : List Pos, s.length ≤ n → s.Nodup →
      weighted rows prior (fun row => indicator row k s) ≤ cap) :
    weighted rows prior (fun row => referenceEvent row k (actualOutcomes row h n t)) ≤
      4^(k-1) * (cap * 4^h) := by
  simpa only [actual_equivalence] using finite_prior_bound rows prior h n k cap t valid hk tail
end C12
