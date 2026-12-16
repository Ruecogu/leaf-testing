import LeafTesting.Information.FanoRange
namespace C12.Aux
open Protocol
open scoped Classical
noncomputable section

def selectedSet (xs : List Nat) (s : Fin xs.length → Bool) :=
  xs.filter (fun x ↦ decide (∃ j : Fin xs.length, xs[j] = x ∧ s j = true))

def decodeSet (xs : List Nat) (n : ℕ) (s : Fin xs.length → Bool) :=
  (selectedSet xs s).take n

theorem decode_legal (xs : List Nat) (nd : xs.Nodup) (n : ℕ) (s : Fin xs.length → Bool) :
    (decodeSet xs n s).length ≤ n ∧ (decodeSet xs n s).Nodup ∧ decodeSet xs n s ⊆ xs := by
  unfold decodeSet selectedSet
  exact ⟨List.length_take_le _ _, (nd.filter _).sublist (List.take_sublist _ _), fun _ h ↦
    (List.mem_filter.mp (List.take_subset _ _ h)).1⟩

theorem decode_perm (xs : List Nat) (nd : xs.Nodup) (n : ℕ) (l : History)
    (hn : (probePositions l).Nodup) (hs : probePositions l ⊆ xs) :
    (decodeSet xs n (probeSet xs n l)).Perm ((probePositions l).take n) := by
  have e : (selectedSet xs (probeSet xs n l)).Perm ((probePositions l).take n) := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) (hn.sublist (List.take_sublist _ _))).mpr
    intro x
    rw [List.mem_filter]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨j,rfl,hj⟩ := of_decide_eq_true h
      exact of_decide_eq_true hj
    · intro hx
      have he := hs (List.take_subset _ _ hx)
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp he
      exact ⟨he,decide_eq_true ⟨j,hj,by simp [probeSet,← List.get_eq_getElem,hj,hx]⟩⟩
  rw [decodeSet,List.take_of_length_le (e.length_eq.le.trans (List.length_take_le _ _))]
  exact e

theorem law_congr_probes (r : Nat → Bool) (m : Mode) (π : Policy)
    (h n k : ℕ) (past : History) (xs : List ℕ) (nd : xs.Nodup)
    (f g : History → ℕ) (eq : ∀ l, (probePositions l).Nodup → probePositions l ⊆ xs → f l = g l) :
    law r m h n k (compile π h past xs) f = law r m h n k (compile π h past xs) g := by
  induction h generalizing n k past xs f g with
  | zero => exact eq [] (by simp [probePositions]) (by simp [probePositions])
  | succ h ih =>
    simp only [compile]
    split
    · rw [law,law,eq [] (by simp [probePositions]) (by simp [probePositions])]
    next he =>
      let p := (π past xs he).1.val
      have pm : p ∈ xs := (π past xs he).1.property
      have lift (y : Bool) (l : History) (d : (probePositions l).Nodup)
          (s : probePositions l ⊆ xs.erase p) :
          f (.probe p y :: l) = g (.probe p y :: l) := by
        apply eq
        · rw [probePositions,List.nodup_cons]
          exact ⟨fun e ↦ ((nd.mem_erase_iff.mp (s e)).1 rfl),d⟩
        · rw [probePositions]
          exact List.cons_subset.mpr ⟨pm,fun _ e ↦ List.erase_subset (s e)⟩
      split
      · simp only [law]
        rw [ih _ _ _ _ (nd.erase p) _ _ (lift true),ih _ _ _ _ (nd.erase p) _ _ (lift false)]
      · rw [law,law]
        congr 1
        apply ih _ _ _ _ (nd.erase p)
        intro l d s
        exact eq _ d (fun _ e ↦ List.erase_subset (s e))

theorem output_win (r : Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (π : Protocol.Policy) (n k : ℕ) (m : Mode) :
    law r m xs.length n k (Protocol.compile π xs.length [] xs)
      (fun l ↦ indicator r k (decodeSet xs n (probeSet xs n l))) =
    law r m xs.length n k (Protocol.compile π xs.length [] xs) (win r n k) := by
  apply law_congr_probes _ _ _ _ _ _ _ _ nd
  intro l d s
  simp only [win,indicator,hits,((decode_perm xs nd n l d s).filter r).length_eq]
  rfl

end
end C12.Aux
