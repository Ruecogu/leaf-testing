import LeafTesting.Dimension.Dimension
namespace C12.Dim

def code (x : Point) := (x.1+x.2)*(x.1+x.2)+x.1

theorem code_lt (x y : Point) (h : x.1+x.2 < y.1+y.2) : code x < code y := by
  have m := Nat.mul_le_mul h h
  simp only [Nat.succ_mul, Nat.mul_succ] at m
  unfold code
  omega

theorem code_inj {x y : Point} (e : code x = code y) : x = y := by
  have f : x.1+x.2 = y.1+y.2 := by
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun h ↦ (Nat.ne_of_lt (code_lt y x h)) e.symm))
      (Nat.le_of_not_gt (fun h ↦ (Nat.ne_of_lt (code_lt x y h)) e))
  unfold code at e
  rw [f] at e
  exact Prod.ext (by omega) (by omega)

def idx : Index → Nat
  | none => 0
  | some x => code x + 1

theorem idx_inj {i j : Index} (h : idx i = idx j) : i = j := by
  cases i <;> cases j <;> simp_all [idx]
  exact code_inj h

def domain (t : Nat) (x : Point) := t ≤ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1^3
def valid (t : Nat) : Index → Prop
  | none => True
  | some (b,i) => t ≤ b ∧ 1 ≤ i ∧ i ≤ b^5

def family (t : Nat) (A : Table) (i : Index) (x : Subtype (domain t)) := block A i x.val

theorem ambient (t : Nat) (A : Table) (d : Nat) (H : Index → Prop)
    (s : Shat (family t A) d H) : Shat (block A) d H := by
  induction d generalizing H with
  | zero => exact s
  | succ d ih =>
    obtain ⟨x,l,r⟩ := s
    exact ⟨x.val, ih _ l, ih _ r⟩

theorem paper_dimension (t : Nat) (A : Table) (nr : NoRect A)
    (support : ∃ i x, valid t i ∧ domain t x ∧ block A i x = true) :
    ∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim (family t A) (valid t) d := by
  obtain ⟨i,x,hi,hx,e⟩ := support
  exact bounded_max (fun m ↦ Shat (family t A) m (valid t)) 20
    ⟨⟨x,hx⟩, ⟨none,True.intro,rfl⟩, ⟨i,hi,e⟩⟩
    (fun m s ↦ dimension_bound A nr _ m (ambient t A m _ s))

def imageClass (t : Nat) (A : Table) :=
  {f : Subtype (domain t) → Bool // ∃ i, valid t i ∧ family t A i = f}

noncomputable def encodeHyp {t : Nat} {A : Table} (f : imageClass t A) :=
  idx (Classical.choose f.property)

theorem encodeHyp_inj {t : Nat} {A : Table} {f g : imageClass t A}
    (eq : encodeHyp f = encodeHyp g) : f = g := by
  have h := idx_inj eq
  have a := (Classical.choose_spec f.property).2
  have b := (Classical.choose_spec g.property).2
  rw [h] at a
  exact Subtype.ext (a.symm.trans b)

theorem encodePoint_inj {t : Nat} {x y : Subtype (domain t)}
    (eq : code x.val = code y.val) : x = y := Subtype.ext (code_inj eq)
end C12.Dim
