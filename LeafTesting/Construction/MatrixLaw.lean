import LeafTesting.Foundations.Decay
namespace C12.Matrix

structure Law (A : Type) where
  E : (A → Nat) → Nat
  add : ∀ f g, E (fun a ↦ f a + g a) = E f + E g
  mul : ∀ c f, E (fun a ↦ c * f a) = c * E f
  mono : ∀ f g, (∀ a, f a ≤ g a) → E f ≤ E g

variable {A : Type}

def Law.mass (P : Law A) := P.E (fun _ ↦ 1)

theorem Law.const (P : Law A) (c : Nat) : P.E (fun _ ↦ c) = c*P.mass := by
  simpa [mass] using P.mul c (fun _ ↦ 1)

def atom (a : A) : Law A where
  E f := f a
  add _ _ := rfl
  mul _ _ := rfl
  mono _ _ h := h a

def bit (T u : Nat) : Law Bool where
  E f := (T-u)*f false + u*f true
  add f g := by simp only [Nat.mul_add]; omega
  mul c f := by rw [Nat.mul_add, Nat.mul_left_comm (T-u) c, Nat.mul_left_comm u c]
  mono f g h := Nat.add_le_add (Nat.mul_le_mul_left _ (h false)) (Nat.mul_le_mul_left _ (h true))

def put (x : Nat → A) (i : Nat) (a : A) (j : Nat) := if j = i then a else x j

def extend (P : Law A) (i : Nat) (Q : Law (Nat → A)) : Law (Nat → A) where
  E f := Q.E (fun x ↦ P.E (fun a ↦ f (put x i a)))
  add f g := by simp only [P.add,Q.add]
  mul c f := by simp only [P.mul,Q.mul]
  mono f g h := Q.mono _ _ (fun x ↦ P.mono _ _ (fun a ↦ h _))

def iid (P : Law A) (x : Nat → A) : List Nat → Law (Nat → A)
  | [] => atom x
  | i::is => extend P i (iid P x is)

theorem mass_iid (P : Law A) (x : Nat → A) (is : List Nat) :
    (iid P x is).mass = P.mass^is.length := by
  induction is with
  | nil => simp [iid,atom,Law.mass]
  | cons i is ih =>
    change (iid P x is).E (fun _ ↦ P.mass) = _
    rw [Law.const, ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]

def prod (f : A → Nat) (x : Nat → A) : List Nat → Nat
  | [] => 1
  | i::is => f (x i)*prod f x is

theorem prod_put (f : A → Nat) (x : Nat → A) (i : Nat) (a : A)
    (s : List Nat) (out : i ∉ s) : prod f (put x i a) s = prod f x s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    simp at out
    rw [prod,prod,ih out.2]
    simp [put,Ne.symm out.1]

theorem prod_erase (f : A → Nat) (x : Nat → A) (i : Nat) (s : List Nat)
    (mem : i ∈ s) : prod f x s = f (x i)*prod f x (s.erase i) := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    by_cases e : j = i
    · subst j; simp [prod]
    · have m := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      rw [List.erase_cons_tail (by simp [e])]
      simp [prod,ih m,Nat.mul_left_comm]


theorem product_law (P : Law A) (x : Nat → A) (f : A → Nat)
    (is s : List Nat) (nd : is.Nodup) (ns : s.Nodup) (sub : s ⊆ is) :
    P.mass^s.length * (iid P x is).E (fun z ↦ prod f z s) =
      (P.E f)^s.length * (iid P x is).mass := by
  induction is generalizing s with
  | nil =>
    have e : s = [] := by simpa using sub
    subst s
    simp [iid,atom,prod,Law.mass]
  | cons i is ih =>
    obtain ⟨_,ni⟩ := List.nodup_cons.mp nd
    rw [mass_iid,List.length_cons,Nat.pow_succ]
    change _ * (iid P x is).E (fun z ↦ P.E (fun a ↦ prod f (put z i a) s)) = _
    by_cases m : i ∈ s
    · have h := ih (s.erase i) ni (ns.erase i) (by
        intro j hj
        rcases List.mem_cons.mp (sub (List.erase_subset hj)) with e|e
        · subst j; exact False.elim (ns.not_mem_erase hj)
        · exact e)
      rw [mass_iid] at h
      have step (z : Nat → A) : P.E (fun a ↦ prod f (put z i a) s) =
          P.E f * prod f z (s.erase i) := by
        simp only [prod_erase f _ i s m,prod_put f z i _ _ ns.not_mem_erase]
        simp only [put, ↓reduceIte, Nat.mul_comm _ (prod f z (s.erase i)), P.mul]
      have l : s.length = (s.erase i).length+1 := by
        rw [List.length_erase_of_mem m]; have := List.length_pos_of_mem m; omega
      simp only [step, Law.mul]
      rw [l,Nat.pow_succ,Nat.pow_succ]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        congrArg (fun u ↦ P.mass*(P.E f*u)) h
    · have h := ih s ni ns (by
        intro j hj
        exact (List.mem_cons.mp (sub hj)).resolve_left (by intro e; subst j; contradiction))
      rw [mass_iid] at h
      simp only [prod_put f _ i _ s m, P.const]
      simp only [Nat.mul_comm _ P.mass, Law.mul]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        congrArg (fun u ↦ P.mass*u) h

end C12.Matrix
