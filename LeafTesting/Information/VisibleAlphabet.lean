import LeafTesting.Information.TranscriptMass
namespace C12.Aux
open Protocol Probe
noncomputable section
open scoped Classical

def leaves : ℕ → Tree ℕ → List History
  | 0,_ => [[]]
  | _+1,.stop => [[]]
  | d+1,.skip x t => (leaves d t).map (.skip x :: ·)
  | d+1,.probe x l r =>
    (leaves d l).map (.probe x false :: ·) ++ (leaves d r).map (.probe x true :: ·)

theorem law_on (r : ℕ → Bool) (m : Mode) (h n k : ℕ) (t : Tree ℕ)
    (f g : History → ℕ) (e : ∀ u ∈ leaves h t, f u = g u) :
    law r m h n k t f = law r m h n k t g := by
  induction h generalizing n k t f g with
  | zero => exact e [] (by simp [leaves])
  | succ h ih =>
    cases t with
    | stop => simp [law,e [] (by simp [leaves])]
    | skip x t =>
      simp only [law]
      congr 1
      apply ih
      intro u hu
      exact e _ (by simp [leaves,hu])
    | probe x l t =>
      let j := if r x then k-1 else k
      have a := ih (n-1) j l (fun u ↦ f (.probe x false :: u))
        (fun u ↦ g (.probe x false :: u)) (fun u hu ↦ e _ (by simp [leaves,hu]))
      have b := ih (n-1) j t (fun u ↦ f (.probe x true :: u))
        (fun u ↦ g (.probe x true :: u)) (fun u hu ↦ e _ (by simp [leaves,hu]))
      unfold j at a b
      simp only [law,a,b]

theorem ref_positive (h n k : ℕ) (t : Tree ℕ) (f : History → ℕ)
    (u : History) (hu : u ∈ leaves h t) (pos : 0 < f u) :
    0 < law (fun _ ↦ false) .ref h n k t f := by
  induction h generalizing n t f u with
  | zero => simp [leaves] at hu; subst u; exact pos
  | succ h ih =>
    cases t with
    | stop =>
      simp [leaves] at hu
      subst u
      simp only [law]
      positivity
    | skip x t =>
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact Nat.mul_pos (by decide : 0 < 4) (ih n t (fun l ↦ f (.skip x :: l)) v hv pos)
    | probe x l t =>
      simp only [law,active,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      rcases List.mem_append.mp hu with a|a
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp a
        exact Nat.add_pos_left (Nat.mul_pos (by decide)
          (ih (n-1) l (fun w ↦ f (.probe x false :: w)) v hv pos)) _
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp a
        exact Nat.add_pos_right _ (ih (n-1) t (fun w ↦ f (.probe x true :: w)) v hv pos)

/-- Exact visible histories on the fixed tree. The dummy branch is unreachable. -/
abbrev Alphabet (h : ℕ) (t : Tree ℕ) := Option ↥(leaves h t).toFinset
def encode (h : ℕ) (t : Tree ℕ) (l : History) : Alphabet h t :=
  if e : l ∈ (leaves h t).toFinset then some ⟨l,e⟩ else none
def read {h : ℕ} {t : Tree ℕ} (s : Alphabet h t) : History :=
  match s with
  | none => []
  | some v => v.val

theorem full_event (r : ℕ → Bool) (m : Mode) (h n k : ℕ) (t : Tree ℕ)
    (b : History → Bool) :
    (∑ s, if b (read (h := h) (t := t) s) then channel r m h n k t (encode h t) s else 0) =
      (law r m h n k t (fun l ↦ if b l then 1 else 0):ℝ)/4^h := by
  rw [channel_event _ _ _ _ _ _ _ (fun s ↦ b (read s))]
  congr 2
  apply law_on
  intro l hl
  simp [encode,read,hl]
end
end C12.Aux
