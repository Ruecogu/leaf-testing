import LeafTesting.Construction.FiniteClass

namespace C12.Protocol
variable {Ω : Type} {M : (Ω → Prop) → Prop}

structure EventOps (M : (Ω → Prop) → Prop) : Prop where
  full : M (fun _ => True)
  empty : M (fun _ => False)
  inter : ∀ {a b}, M a → M b → M (fun w => a w ∧ b w)
  union : ∀ {a b}, M a → M b → M (fun w => a w ∨ b w)

def DecisionFibers (M : (Ω → Prop) → Prop) (rule : Ω → Policy) : Prop :=
  ∀ h r ne c, M (fun w => rule w h r ne = c)

private theorem fixedEvent (ops : EventOps M) (p : Prop) : M (fun _ => p) := by
  by_cases hp : p
  · simpa only [hp] using (show M (fun _ => True) from ops.full)
  · simp only [hp]
    exact ops.empty

private theorem finiteSplit {α : Type} (ops : EventOps M) (L : List α)
    (f : Ω → α) (mem : ∀ w, f w ∈ L) (fiber : ∀ a, M (fun w => f w = a))
    (P : Ω → Prop) (branch : ∀ a, ∃ Q, M Q ∧ ∀ w, f w = a → (P w ↔ Q w)) :
    M P := by
  suffices s : ∀ l : List α, M (fun w => f w ∈ l ∧ P w) by
    simpa only [mem, true_and] using s L
  intro l
  induction l with
  | nil => simpa using ops.empty
  | cons a l ih =>
    obtain ⟨Q, hQ, eq⟩ := branch a
    have e : (fun w => f w ∈ a :: l ∧ P w) =
        (fun w => (f w = a ∧ Q w) ∨ (f w ∈ l ∧ P w)) := by
      funext w
      by_cases h : f w = a
      · simp [eq w h,h]
      · simp [h]
    rw [e]
    exact ops.union (ops.inter (fiber a) hQ) ih

theorem execute_preimage (ops : EventOps M) (rule : Ω → Policy)
    (meas : DecisionFibers M rule) (row : Nat → Bool) (e : Nat → Fin 4)
    (fuel : Nat) (hist : History) (remaining : List Nat) (P : History → Prop) :
    M (fun w => P (execute (rule w) row e fuel hist remaining)) := by
  induction fuel generalizing hist remaining P with
  | zero => simp only [execute]; exact fixedEvent ops _
  | succ fuel ih =>
    by_cases ne : remaining = []
    · simp only [execute, dite_eq_left ne]; exact fixedEvent ops _
    apply finiteSplit ops (remaining.attach.flatMap (fun p => [(p,false),(p,true)]))
      (fun w => rule w hist remaining ne) _ (meas hist remaining ne)
    · rintro ⟨p,b⟩
      let o : Observation := if b then .probe p.val (row p.val || e p.val == 3) else .skip p.val
      refine ⟨_, ih (o :: hist) (remaining.erase p.val) (fun t => P (o :: t)), ?_⟩
      intro w hw
      change rule w hist remaining ne = (p,b) at hw
      cases b <;> simp [execute,ne,hw,o]
    · intro w
      apply List.mem_flatMap.mpr
      refine ⟨(rule w hist remaining ne).1, by simp, ?_⟩
      generalize rule w hist remaining ne = c
      rcases c with ⟨p,b⟩
      cases b <;> simp

theorem learner_preimage (ops : EventOps M) (rule : Ω → Policy)
    (meas : DecisionFibers M rule) (row : Nat → Bool) (e : Nat → Fin 4)
    (fuel : Nat) (hist : History) (remaining : List Nat) (P : Nat → Prop) :
    M (fun w => P (Trace.learner row e (execute (rule w) row e fuel hist remaining))) :=
  execute_preimage ops rule meas row e fuel hist remaining (fun t => P (Trace.learner row e t))

theorem learner_le_fuel (policy : Policy) (row : Nat → Bool) (e : Nat → Fin 4)
    (fuel : Nat) (hist : History) (remaining : List Nat) :
    Trace.learner row e (execute policy row e fuel hist remaining) ≤ fuel := by
  induction fuel generalizing hist remaining with
  | zero => simp [execute,Trace.learner]
  | succ fuel ih =>
    simp only [execute]
    split
    · simp [Trace.learner]
    · split <;> simp only [Trace.learner] <;> rw [Nat.add_comm] <;>
        apply Nat.add_le_add (ih _ _) <;> split <;> decide

end C12.Protocol
