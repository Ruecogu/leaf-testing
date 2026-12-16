import LeafTesting.Probing.Prefilled

namespace C12

theorem productSum_if_coordinate {Pos : Type} [DecidableEq Pos]
    (coords : List Pos) (p : Pos) (fresh : p ∉ coords)
    (noise : Pos → Fin 4) (marked : Bool) (f0 f1 : (Pos → Fin 4) → Nat) :
    productSum coords noise (fun env ↦ if marked || env p == 3 then f1 env else f0 env) =
      if marked || noise p == 3 then productSum coords noise f1 else productSum coords noise f0 := by
  induction coords generalizing noise with
  | nil => rfl
  | cons q qs ih =>
    have hpq : p ≠ q := by intro e; apply fresh; simp [e]
    have hpqs : p ∉ qs := by intro hm; exact fresh (List.mem_cons_of_mem q hm)
    simp only [productSum]
    have heq : (fun v ↦ productSum qs (setNoise noise q v)
        (fun env ↦ if marked || env p == 3 then f1 env else f0 env)) =
        (fun v ↦ if marked || noise p == 3 then productSum qs (setNoise noise q v) f1
          else productSum qs (setNoise noise q v) f0) := by
      funext v
      rw [ih hpqs]
      simp [setNoise, hpq]
    rw [heq]
    split <;> rfl

end C12

namespace C12

theorem productSum_head_invariant {Pos : Type} [DecidableEq Pos] (coords : List Pos)
    (p : Pos) (fresh : p ∉ coords) (noise : Pos → Fin 4) (f : (Pos → Fin 4) → Nat)
    (inv : ∀ env v, f (setNoise env p v) = f env) :
    productSum (p::coords) noise f = 4 * productSum coords noise f := by
  simp only [productSum]
  have hf : (fun v ↦ productSum coords (setNoise noise p v) f) =
      (fun _ : Fin 4 ↦ productSum coords noise f) := by
    funext v
    exact productSum_update_irrelevant coords p fresh f inv noise v
  rw [hf]
  simp [sumFour]
  omega

end C12

namespace C12

theorem productSum_head_branch {Pos : Type} [DecidableEq Pos] (coords : List Pos)
    (p : Pos) (fresh : p ∉ coords) (noise : Pos → Fin 4) (marked : Bool)
    (f0 f1 : (Pos → Fin 4) → Nat)
    (inv0 : ∀ env v, f0 (setNoise env p v) = f0 env)
    (inv1 : ∀ env v, f1 (setNoise env p v) = f1 env) :
    4 * productSum (p::coords) noise
      (fun env ↦ if marked || env p == 3 then f1 env else f0 env) =
      (if marked then 0 else 3) * productSum (p::coords) noise f0 +
      (if marked then 4 else 1) * productSum (p::coords) noise f1 := by
  have hb : productSum (p::coords) noise
      (fun env ↦ if marked || env p == 3 then f1 env else f0 env) =
      (if marked then 0 else 3) * productSum coords noise f0 +
      (if marked then 4 else 1) * productSum coords noise f1 := by
    simp only [productSum]
    have hf : (fun v ↦ productSum coords (setNoise noise p v)
        (fun env ↦ if marked || env p == 3 then f1 env else f0 env)) =
        (fun v ↦ if marked || v == 3 then productSum coords (setNoise noise p v) f1
          else productSum coords (setNoise noise p v) f0) := by
      funext v
      rw [productSum_if_coordinate coords p fresh]
      simp [setNoise]
    rw [hf]
    exact product_branch_sum coords p fresh noise marked f0 f1 inv0 inv1
  rw [hb, productSum_head_invariant coords p fresh noise f0 inv0,
    productSum_head_invariant coords p fresh noise f1 inv1]
  cases marked <;> simp <;> omega
end C12

namespace C12
theorem nodup_split_at {Pos : Type} (coords : List Pos) (p : Pos)
    (mem : p ∈ coords) (nd : coords.Nodup) :
    ∃ pre post, coords = pre ++ p::post ∧ p ∉ pre ∧ p ∉ post := by
  induction coords with
  | nil => simp at mem
  | cons q qs ih =>
    have nd' := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq | htail
    · subst q
      exact ⟨[], qs, rfl, by simp, nd'.1⟩
    · have hpq : p ≠ q := by
        intro e
        subst q
        exact nd'.1 htail
      obtain ⟨pre, post, he, hpre, hpost⟩ := ih htail nd'.2
      refine ⟨q::pre, post, ?_, ?_, hpost⟩
      · simp [he]
      · intro hm
        rcases List.mem_cons.mp hm with eq | hm
        · exact hpq eq
        · exact hpre hm
end C12



namespace C12
theorem productSum_branch {Pos : Type} [DecidableEq Pos] (coords : List Pos)
    (nd : coords.Nodup) (p : Pos) (mem : p ∈ coords) (noise : Pos → Fin 4) (marked : Bool)
    (f0 f1 : (Pos → Fin 4) → Nat)
    (inv0 : ∀ env v, f0 (setNoise env p v) = f0 env)
    (inv1 : ∀ env v, f1 (setNoise env p v) = f1 env) :
    4 * productSum coords noise (fun env ↦ if marked || env p == 3 then f1 env else f0 env) =
      (if marked then 0 else 3) * productSum coords noise f0 +
      (if marked then 4 else 1) * productSum coords noise f1 := by
  obtain ⟨pre, post, he, hfpre, hfpost⟩ := nodup_split_at coords p mem nd
  subst coords
  have hf : p ∉ pre ++ post := by simp [hfpre, hfpost]
  rw [productSum_move_front pre post p hfpre noise,
      productSum_move_front pre post p hfpre noise,
      productSum_move_front pre post p hfpre noise]
  exact productSum_head_branch (pre ++ post) p hf noise marked f0 f1 inv0 inv1
end C12

namespace C12
/-- All positions in either feedback branch are in the finite noise table. -/
def TreeCovered {Pos : Type} (coords : List Pos) : Tree Pos → Prop
  | .stop => True
  | .skip p t => p ∈ coords ∧ TreeCovered coords t
  | .probe p z o => p ∈ coords ∧ TreeCovered coords z ∧ TreeCovered coords o

def outEval {Pos : Type} (xs : List (Nat × List Pos)) (f : List Pos → Nat) : Nat :=
  weighted xs Prod.fst (fun x ↦ f x.2)

theorem outEval_nil {Pos : Type} (f : List Pos → Nat) : outEval [] f = 0 := rfl

theorem outEval_cons {Pos : Type} (w : Nat) (s : List Pos) (xs : List (Nat × List Pos))
    (f : List Pos → Nat) : outEval ((w,s)::xs) f = w * f s + outEval xs f := rfl

theorem outEval_append {Pos : Type} (xs ys : List (Nat × List Pos)) (f : List Pos → Nat) :
    outEval (xs ++ ys) f = outEval xs f + outEval ys f := by
  induction xs with
  | nil => simp [outEval_nil]
  | cons a xs ih => rcases a with ⟨w,s⟩; simp [outEval_cons, ih, Nat.add_assoc]

theorem outEval_map {Pos : Type} (xs : List (Nat × List Pos)) (c : Nat)
    (g : List Pos → List Pos) (f : List Pos → Nat) :
    outEval (xs.map (fun (w,s) ↦ (c*w, g s))) f = c * outEval xs (fun s ↦ f (g s)) := by
  induction xs with
  | nil => simp [outEval_nil]
  | cons a xs ih =>
    rcases a with ⟨w,s⟩
    simp only [List.map_cons, outEval_cons, ih, Nat.mul_add, Nat.mul_assoc]

end C12

namespace C12
theorem wholeTree_event {Pos : Type} [DecidableEq Pos] (row : Pos → Bool)
    (coords : List Pos) (nd : coords.Nodup) (noise : Pos → Fin 4)
    (h n : Nat) (t : Tree Pos) (used : List Pos)
    (valid : FreshTree used t) (cover : TreeCovered coords t) (f : List Pos → Nat) :
    4^h * productSum coords noise (fun env ↦ f (preRun row env h n t)) =
      4^coords.length * outEval (actualOutcomes row h n t) f := by
  induction h generalizing n t used f with
  | zero =>
    simp only [preRun, actualOutcomes, Nat.pow_zero, Nat.one_mul, outEval_cons, outEval_nil,
      Nat.add_zero]
    exact productSum_constant coords noise (f [])
  | succ h ih =>
    cases n with
    | zero =>
      simp only [preRun, actualOutcomes, outEval_cons, outEval_nil, Nat.add_zero]
      rw [productSum_constant]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    | succ n =>
      cases t with
      | stop =>
        simp only [preRun, actualOutcomes, outEval_cons, outEval_nil, Nat.add_zero]
        rw [productSum_constant]
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      | skip p t =>
        simp only [FreshTree] at valid
        simp only [TreeCovered] at cover
        simp only [preRun, actualOutcomes]
        change 4^(h+1) * productSum coords noise (fun env ↦ f (preRun row env h (n+1) t)) =
          4^coords.length * outEval ((actualOutcomes row h (n+1) t).map (fun (w,s) ↦ (4*w, id s))) f
        rw [outEval_map]
        change 4^(h+1) * productSum coords noise (fun env ↦ f (preRun row env h (n+1) t)) =
          4^coords.length * (4 * outEval (actualOutcomes row h (n+1) t) f)
        have q := ih (n+1) t (p::used) valid.2 cover.2 f
        simp only [Nat.pow_succ]
        rw [Nat.mul_comm (4^h) 4, Nat.mul_assoc, q]
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      | probe p z o =>
        simp only [FreshTree] at valid
        simp only [TreeCovered] at cover
        have inv0 : ∀ env v, (fun e ↦ f (p :: preRun row e h n z)) (setNoise env p v) =
            (fun e ↦ f (p :: preRun row e h n z)) env := by
          intro env v
          dsimp only
          rw [visited_update_invariant row env h n z (p::used) valid.2.1 p (by simp) v]
        have inv1 : ∀ env v, (fun e ↦ f (p :: preRun row e h n o)) (setNoise env p v) =
            (fun e ↦ f (p :: preRun row e h n o)) env := by
          intro env v
          dsimp only
          rw [visited_update_invariant row env h n o (p::used) valid.2.2 p (by simp) v]
        have branch := productSum_branch coords nd p cover.1 noise (row p)
          (fun e ↦ f (p :: preRun row e h n z))
          (fun e ↦ f (p :: preRun row e h n o)) inv0 inv1
        have qz := ih n z (p::used) valid.2.1 cover.2.1 (fun s ↦ f (p::s))
        have qo := ih n o (p::used) valid.2.2 cover.2.2 (fun s ↦ f (p::s))
        simp only [preRun, actualOutcomes, apply_ite]
        rw [outEval_append, outEval_map, outEval_map]
        simp only [Nat.pow_succ]
        calc
          (4^h * 4) * productSum coords noise (fun env ↦
              if row p || env p == 3 then f (p :: preRun row env h n o)
              else f (p :: preRun row env h n z)) =
            4^h * (4 * productSum coords noise (fun env ↦
              if row p || env p == 3 then f (p :: preRun row env h n o)
              else f (p :: preRun row env h n z))) := by simp [Nat.mul_assoc]
          _ = 4^h * ((if row p then 0 else 3) * productSum coords noise
                (fun e ↦ f (p :: preRun row e h n z)) +
              (if row p then 4 else 1) * productSum coords noise
                (fun e ↦ f (p :: preRun row e h n o))) := congrArg (fun x ↦ 4^h*x) branch
          _ = 4^coords.length * ((if row p then 0 else 3) *
                outEval (actualOutcomes row h n z) (fun s ↦ f (p::s)) +
              (if row p then 4 else 1) *
                outEval (actualOutcomes row h n o) (fun s ↦ f (p::s))) := by
              simp only [Nat.mul_add]
              simp only [Nat.mul_left_comm] at qz qo ⊢
              rw [qz, qo]
end C12





namespace C12
theorem preassigned_mass_scaled {Pos : Type} [DecidableEq Pos] (row : Pos → Bool)
    (coords : List Pos) (nd : coords.Nodup) (noise : Pos → Fin 4)
    (h n k : Nat) (t : Tree Pos) (used : List Pos)
    (valid : FreshTree used t) (cover : TreeCovered coords t) :
    4^h * productSum coords noise (fun env ↦ indicator row k (preRun row env h n t)) =
      4^coords.length * mass row true h n k t := by
  have q := wholeTree_event row coords nd noise h n t used valid cover (indicator row k)
  have e : outEval (actualOutcomes row h n t) (indicator row k) = mass row true h n k t := by
    rw [← actual_equivalence, event_as_weighted]
    rfl
  rw [e] at q
  exact q

theorem preassigned_mass {Pos : Type} [DecidableEq Pos] (row : Pos → Bool)
    (coords : List Pos) (nd : coords.Nodup) (noise : Pos → Fin 4)
    (n k : Nat) (t : Tree Pos) (used : List Pos)
    (valid : FreshTree used t) (cover : TreeCovered coords t) :
    productSum coords noise (fun env ↦ indicator row k (preRun row env coords.length n t)) =
      mass row true coords.length n k t := by
  apply Nat.eq_of_mul_eq_mul_left (n := 4^coords.length) (Nat.pow_pos (by decide))
  exact preassigned_mass_scaled row coords nd noise coords.length n k t used valid cover
end C12


namespace C12
theorem preassigned_prior_bound {Pos : Type} [DecidableEq Pos] (rows : List (Pos → Bool))
    (prior : (Pos → Bool) → Nat) (coords : List Pos) (nd : coords.Nodup)
    (noise : Pos → Fin 4) (n k cap : Nat) (t : Tree Pos)
    (valid : FreshTree [] t) (cover : TreeCovered coords t) (hk : 0 < k)
    (tail : ∀ s : List Pos, s.length ≤ n → s.Nodup →
      weighted rows prior (fun row ↦ indicator row k s) ≤ cap) :
    weighted rows prior (fun row ↦ productSum coords noise
      (fun env ↦ indicator row k (preRun row env coords.length n t))) ≤
      4^(k-1) * (cap * 4^coords.length) := by
  have eqf : (fun row ↦ productSum coords noise
      (fun env ↦ indicator row k (preRun row env coords.length n t))) =
      (fun row ↦ mass row true coords.length n k t) := by
    funext row
    exact preassigned_mass row coords nd noise n k t [] valid cover
  rw [eqf]
  exact finite_prior_bound rows prior coords.length n k cap t valid hk tail
end C12

namespace C12
theorem zero_row_outcomes {Pos : Type} (h n : Nat) (t : Tree Pos) :
    actualOutcomes (fun _ : Pos ↦ false) h n t = outcomes h n t := by
  induction h generalizing n t with
  | zero => rfl
  | succ h ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases t with
      | stop => rfl
      | skip p t => simp only [actualOutcomes, outcomes, ih]
      | probe p z o => simp only [actualOutcomes, outcomes, Bool.false_eq_true, ↓reduceIte,
          Nat.one_mul, ih]
end C12

namespace C12
theorem preassigned_reference_mass {Pos : Type} [DecidableEq Pos] (row : Pos → Bool)
    (coords : List Pos) (nd : coords.Nodup) (noise : Pos → Fin 4)
    (n k : Nat) (t : Tree Pos) (used : List Pos)
    (valid : FreshTree used t) (cover : TreeCovered coords t) :
    productSum coords noise (fun env ↦ indicator row k
      (preRun (fun _ ↦ false) env coords.length n t)) =
      mass row false coords.length n k t := by
  have q := wholeTree_event (fun _ ↦ false) coords nd noise coords.length n t used valid cover
    (indicator row k)
  rw [zero_row_outcomes] at q
  have e : outEval (outcomes coords.length n t) (indicator row k) =
      mass row false coords.length n k t := by
    rw [← reference_equivalence, event_as_weighted]
    rfl
  rw [e] at q
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) q
end C12
