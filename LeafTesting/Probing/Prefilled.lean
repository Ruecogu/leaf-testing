import LeafTesting.Probing.Comparison

namespace C12

/-- Fixed four-valued noise table, sampled before running the tree. -/
def preRun {Pos : Type} (row : Pos → Bool) (noise : Pos → Fin 4) :
    Nat → Nat → Tree Pos → List Pos
  | 0, _, _ => []
  | _+1, 0, _ => []
  | _+1, _+1, .stop => []
  | h+1, n+1, .skip _ t => preRun row noise h (n+1) t
  | h+1, n+1, .probe p z o =>
      p :: if row p || noise p == 3 then preRun row noise h n o
           else preRun row noise h n z

theorem preRun_agree {Pos : Type} (row : Pos → Bool) (a b : Pos → Fin 4)
    (h n : Nat) (t : Tree Pos) (used : List Pos) (valid : FreshTree used t)
    (agree : ∀ p, p ∉ used → a p = b p) :
    preRun row a h n t = preRun row b h n t := by
  induction h generalizing n t used with
  | zero => rfl
  | succ h ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases t with
      | stop => rfl
      | skip p t =>
        simp only [FreshTree] at valid
        simp only [preRun]
        apply ih (n+1) t (p::used) valid.2
        intro q hq
        exact agree q (by intro hm; exact hq (List.mem_cons_of_mem p hm))
      | probe p z o =>
        simp only [FreshTree] at valid
        have hp := agree p valid.1
        simp only [preRun, hp]
        split
        · apply congrArg (List.cons p)
          apply ih n o (p::used) valid.2.2
          intro q hq
          exact agree q (by intro hm; exact hq (List.mem_cons_of_mem p hm))
        · apply congrArg (List.cons p)
          apply ih n z (p::used) valid.2.1
          intro q hq
          exact agree q (by intro hm; exact hq (List.mem_cons_of_mem p hm))

end C12

namespace C12
def setNoise {Pos : Type} [DecidableEq Pos] (noise : Pos → Fin 4)
    (p : Pos) (v : Fin 4) : Pos → Fin 4 := fun q ↦ if q = p then v else noise q

theorem visited_update_invariant {Pos : Type} [DecidableEq Pos] (row : Pos → Bool)
    (noise : Pos → Fin 4) (h n : Nat) (t : Tree Pos) (used : List Pos)
    (valid : FreshTree used t) (p : Pos) (hp : p ∈ used) (v : Fin 4) :
    preRun row (setNoise noise p v) h n t = preRun row noise h n t := by
  apply preRun_agree row _ _ h n t used valid
  intro q hq
  simp only [setNoise]
  have hne : q ≠ p := by intro e; subst q; exact hq hp
  simp [hne]
end C12

namespace C12
/-- Sum over four equally likely values; normalizing factor is four. -/
def sumFour (f : Fin 4 → Nat) : Nat := f 0 + f 1 + f 2 + f 3

theorem sumFour_commute (f : Fin 4 → Fin 4 → Nat) :
    sumFour (fun x ↦ sumFour (fun y ↦ f x y)) =
      sumFour (fun y ↦ sumFour (fun x ↦ f x y)) := by
  simp only [sumFour]
  omega

theorem setNoise_commute {Pos : Type} [DecidableEq Pos] (noise : Pos → Fin 4)
    (p q : Pos) (hpq : p ≠ q) (u v : Fin 4) :
    setNoise (setNoise noise p u) q v = setNoise (setNoise noise q v) p u := by
  funext x
  simp only [setNoise]
  split <;> split <;> simp_all

/-- Integer product measure over a list of noise coordinates. -/
def productSum {Pos : Type} [DecidableEq Pos] (coords : List Pos)
    (noise : Pos → Fin 4) (f : (Pos → Fin 4) → Nat) : Nat :=
  match coords with
  | [] => f noise
  | p::rest => sumFour (fun v ↦ productSum rest (setNoise noise p v) f)

end C12

namespace C12
theorem productSum_swap {Pos : Type} [DecidableEq Pos] (p q : Pos) (hpq : p ≠ q)
    (rest : List Pos) (noise : Pos → Fin 4) (f : (Pos → Fin 4) → Nat) :
    productSum (p::q::rest) noise f = productSum (q::p::rest) noise f := by
  simp only [productSum]
  rw [sumFour_commute]
  congr 1
  funext u
  congr 1
  funext v
  rw [setNoise_commute noise p q hpq]
end C12

namespace C12
theorem four_feedback_weights (marked : Bool) (zeroMass oneMass : Nat) :
    sumFour (fun v ↦ if marked || v == 3 then oneMass else zeroMass) =
      (if marked then 0 else 3) * zeroMass + (if marked then 4 else 1) * oneMass := by
  cases marked <;> simp [sumFour] <;> omega
end C12

namespace C12
theorem productSum_move_front {Pos : Type} [DecidableEq Pos] (pre suffix : List Pos)
    (p : Pos) (fresh : p ∉ pre) (noise : Pos → Fin 4) (f : (Pos → Fin 4) → Nat) :
    productSum (pre ++ p::suffix) noise f = productSum (p::(pre ++ suffix)) noise f := by
  induction pre generalizing noise with
  | nil => rfl
  | cons q qs ih =>
    have hpq : q ≠ p := by
      intro eq
      apply fresh
      simp [eq]
    have hpqs : p ∉ qs := by
      intro hm
      exact fresh (List.mem_cons_of_mem q hm)
    change sumFour (fun v ↦ productSum (qs ++ p::suffix) (setNoise noise q v) f) = _
    have heq : (fun v ↦ productSum (qs ++ p::suffix) (setNoise noise q v) f) =
        (fun v ↦ productSum (p::(qs ++ suffix)) (setNoise noise q v) f) := by
      funext v
      exact ih hpqs (setNoise noise q v)
    rw [heq]
    change productSum (q::p::(qs ++ suffix)) noise f = productSum (p::q::(qs ++ suffix)) noise f
    exact productSum_swap q p hpq _ noise f
end C12


namespace C12
theorem productSum_update_irrelevant {Pos : Type} [DecidableEq Pos] (coords : List Pos)
    (p : Pos) (fresh : p ∉ coords) (f : (Pos → Fin 4) → Nat)
    (hinv : ∀ noise v, f (setNoise noise p v) = f noise)
    (noise : Pos → Fin 4) (v : Fin 4) :
    productSum coords (setNoise noise p v) f = productSum coords noise f := by
  induction coords generalizing noise with
  | nil => exact hinv noise v
  | cons q qs ih =>
    have hpq : p ≠ q := by
      intro eq
      apply fresh
      simp [eq]
    have hpqs : p ∉ qs := by
      intro hm
      exact fresh (List.mem_cons_of_mem q hm)
    simp only [productSum]
    congr 1
    funext u
    rw [setNoise_commute noise p q hpq]
    exact ih hpqs (setNoise noise q u)
end C12

namespace C12
/-- After removing the current coordinate, sums of future branches do not
    depend on its value; the four choices yield the feedback weights. -/
theorem product_branch_sum {Pos : Type} [DecidableEq Pos] (coords : List Pos)
    (p : Pos) (fresh : p ∉ coords) (noise : Pos → Fin 4) (marked : Bool)
    (f0 f1 : (Pos → Fin 4) → Nat)
    (inv0 : ∀ env v, f0 (setNoise env p v) = f0 env)
    (inv1 : ∀ env v, f1 (setNoise env p v) = f1 env) :
    sumFour (fun v ↦ if marked || v == 3 then productSum coords (setNoise noise p v) f1
      else productSum coords (setNoise noise p v) f0) =
      (if marked then 0 else 3) * productSum coords noise f0 +
      (if marked then 4 else 1) * productSum coords noise f1 := by
  have h : (fun v : Fin 4 ↦ if marked || v == 3 then productSum coords (setNoise noise p v) f1
      else productSum coords (setNoise noise p v) f0) =
      (fun v ↦ if marked || v == 3 then productSum coords noise f1 else productSum coords noise f0) := by
    funext v
    rw [productSum_update_irrelevant coords p fresh f1 inv1 noise v,
      productSum_update_irrelevant coords p fresh f0 inv0 noise v]
  rw [h]
  exact four_feedback_weights marked _ _
end C12

namespace C12
theorem productSum_constant {Pos : Type} [DecidableEq Pos] (coords : List Pos)
    (noise : Pos → Fin 4) (c : Nat) :
    productSum coords noise (fun _ ↦ c) = 4^coords.length * c := by
  induction coords generalizing noise with
  | nil => simp [productSum]
  | cons p ps ih =>
    simp only [productSum, ih, sumFour, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (4 ^ ps.length) 4, Nat.mul_assoc]
    omega
end C12




namespace C12
theorem preRun_branch_sum {Pos : Type} [DecidableEq Pos] (row : Pos → Bool)
    (coords used : List Pos) (p : Pos) (fresh : p ∉ coords)
    (z o : Tree Pos) (hz : FreshTree (p::used) z) (ho : FreshTree (p::used) o)
    (h n k : Nat) (noise : Pos → Fin 4) :
    sumFour (fun v ↦ if row p || v == 3 then
      productSum coords (setNoise noise p v) (fun env ↦ indicator row k (p::preRun row env h n o))
      else productSum coords (setNoise noise p v) (fun env ↦ indicator row k (p::preRun row env h n z))) =
    (if row p then 0 else 3) * productSum coords noise
      (fun env ↦ indicator row k (p::preRun row env h n z)) +
    (if row p then 4 else 1) * productSum coords noise
      (fun env ↦ indicator row k (p::preRun row env h n o)) := by
  apply product_branch_sum coords p fresh noise (row p)
  · intro env v
    rw [visited_update_invariant row env h n z (p::used) hz p (by simp) v]
  · intro env v
    rw [visited_update_invariant row env h n o (p::used) ho p (by simp) v]
end C12
