import LeafTesting.Dimension.Shattering
namespace C12.Dim
abbrev Point := Nat × Nat
abbrev Index := Option (Nat × Nat)
abbrev Table := Nat → Nat → Nat → Bool

def block (A : Table) : Index → Point → Bool
  | none, _ => false
  | some (b,i), (c,j) => if b = c then A b i j else false

def rid : Index → Nat
  | none => 0
  | some r => r.2

def NoRect (A : Table) : Prop :=
  ∀ b (rs cs : List Nat), rs.Nodup → rs.length = 32 → cs.Nodup → cs.length = 16 →
    (∀ i ∈ rs, ∀ j ∈ cs, A b i j = true) → False

theorem marked {A : Table} {i : Index} {x : Point} (m : block A i x = true) :
    i = some (x.1, rid i) ∧ A x.1 (rid i) x.2 = true := by
  obtain ⟨c,j⟩ := x
  cases i with
  | none => contradiction
  | some r =>
    obtain ⟨b,i⟩ := r
    by_cases e : b = c <;> simp_all [block, rid]

theorem project {α : Type} (l : List α) (f : α → Nat) (back : Nat → α)
    (nd : l.Nodup) (inv : ∀ x ∈ l, back (f x) = x) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,hps⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_, ih hps (fun x h ↦ inv x (by simp [h]))⟩
    intro h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    have e := inv x (by simp [hx])
    rw [eq, inv p (by simp)] at e
    exact hp (e.symm ▸ hx)

theorem lift_noRect (A : Table) (nr : NoRect A)
    (is : List Index) (xs : List Point) (ni : is.Nodup) (li : is.length = 32)
    (nx : xs.Nodup) (lx : xs.length = 16)
    (all : ∀ i ∈ is, ∀ x ∈ xs, block A i x = true) : False := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil xs (show xs ≠ [] by intro e; simp [e] at lx)
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil is (show is ≠ [] by intro e; simp [e] at li)
  have same (x) (hx : x ∈ xs) : x.1 = p.1 := by
    have e := (marked (all q hq x hx)).1.symm.trans (marked (all q hq p hp)).1
    exact (Prod.mk.inj (Option.some.inj e)).1
  apply nr p.1 (is.map rid) (xs.map Prod.snd)
    (project is rid (fun i ↦ some (p.1,i)) ni (fun i hi ↦ (marked (all i hi p hp)).1.symm))
    (by simp [li]) (project xs Prod.snd (fun j ↦ (p.1,j)) nx
      (fun x hx ↦ by rw [← same x hx])) (by simp [lx])
  intro i hi j hj
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
  rw [← same x hx]
  exact (marked (all r hr x hx)).2
