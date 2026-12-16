import LeafTesting.Pointwise.Elim
namespace C12.Elim
open Protocol Adaptive

private def valid (cs : List Rule) (r : Rule) (h : History) : Prop :=
  zeros h ≤ cs.length ∧ (r ∈ cs → zeros h + 1 ≤ cs.length) ∧
    ∀ f ∈ cs, (∀ p, f p = true → r p = true) → ∀ p, Observation.skip p ∈ h → f p = false

private theorem valid_nil (cs : List Rule) (r : Rule) : valid cs r [] := by
  refine ⟨Nat.zero_le _, fun hr ↦ List.length_pos_of_mem hr, ?_⟩
  simp

private theorem valid_run (cs : List Rule) (r : Rule) (e : Env)
    (fuel : Nat) (hist : History) (xs : List Nat) :
    valid (survivors cs hist) r (execute (policy cs) r e fuel hist xs) := by
  induction fuel generalizing hist xs with
  | zero => exact valid_nil _ _
  | succ fuel ih =>
    cases xs with
    | nil => simpa [execute] using valid_nil (survivors cs hist) r
    | cons x xs =>
      simp only [execute, List.cons_ne_nil, ↓reduceDIte, policy, List.erase_cons_head]
      split
      next hit =>
        cases y : (r x || e x == 3) with
        | true =>
          have q := ih (.probe x true :: hist) xs
          simpa [valid,zeros,survivors] using q
        | false =>
          have rx : r x = false := (Bool.or_eq_false_iff.mp y).1
          have q := ih (.probe x false :: hist) xs
          simp only [valid,survivors] at q
          have drop : ((survivors cs hist).filter (fun f ↦ !f x)).length < (survivors cs hist).length := by
            obtain ⟨g,hg,a⟩ := List.any_eq_true.mp hit
            exact List.length_filter_lt_length_iff_exists.mpr ⟨g,hg,by simp [a]⟩
          simp only [valid,zeros,List.mem_cons,reduceCtorEq,false_or]
          refine ⟨by have := q.1; omega, ?_, ?_⟩
          · intro hr
            have := q.2.1 (List.mem_filter.mpr ⟨hr, by simp [rx]⟩)
            omega
          · intro f hf hs
            have nf : f x ≠ true := fun hx ↦ by have := hs x hx; simp [rx] at this
            exact q.2.2 f (List.mem_filter.mpr ⟨hf,by simp [nf]⟩) hs
      next miss =>
        have q := ih (.skip x :: hist) xs
        simp only [valid,survivors] at q
        refine ⟨q.1,q.2.1,?_⟩
        intro f hf hs p hp
        rcases List.mem_cons.mp hp with eq|hm
        · cases eq
          exact Bool.eq_false_iff.mpr (fun hx ↦ miss (List.any_eq_true.mpr ⟨f,hf,hx⟩))
        · exact q.2.2 f hf hs p hm

theorem survival (xs : List Nat) (cs : List Rule) (r : Rule) (e : Env) :
    let h := play xs (policy cs) r e
    zeros h ≤ cs.length ∧ (r ∈ cs → zeros h + 1 ≤ cs.length) ∧
    ∀ f ∈ cs, (∀ p, f p = true → r p = true) → ∀ p, Observation.skip p ∈ h → f p = false :=
  valid_run cs r e xs.length [] xs

private theorem count_nil (r : Rule) (h : History)
    (ok : ∀ p, Observation.skip p ∈ h → r p = false) : Counts.bCount r h = 0 := by
  induction h with
  | nil => rfl
  | cons z h ih =>
    have q := ih (fun p hp ↦ ok p (List.mem_cons_of_mem z hp))
    cases z with
    | probe => exact q
    | skip p => simp [Counts.bCount,ok p (by simp),q]

theorem no_miss (xs : List Nat) (cs : List Rule) (r : Rule) (e : Env) (hr : r ∈ cs) :
    Counts.bCount r (play xs (policy cs) r e) = 0 :=
  count_nil _ _ ((survival xs cs r e).2.2 r hr (fun _ a ↦ a))

end C12.Elim
