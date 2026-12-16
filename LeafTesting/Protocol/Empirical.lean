import LeafTesting.LowerBound.FixedLabels

namespace C12.Empirical
open Protocol Adaptive Indexed

variable {H X : Type}

/-- No finite enumeration of the class is needed. -/
theorem minimum (f : H → Nat) (a : H) : ∃ i, ∀ j, f i ≤ f j := by
  suffices ∀ n, ∀ b, f b = n → ∃ i, ∀ j, f i ≤ f j from this _ a rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hb
    by_cases h : ∃ j, f j < n
    · obtain ⟨j,hj⟩ := h
      exact ih _ hj j rfl
    · exact ⟨b, fun j ↦ hb.symm ▸ Nat.le_of_not_gt (fun hj ↦ h ⟨j,hj⟩)⟩

def errors (xs : List Nat) (p y : Nat → Bool) : Nat :=
  (xs.map (fun j ↦ if p j == y j then 0 else 1)).sum

noncomputable def best [Nonempty H] (h : H → X → Bool) (x : Nat → X)
    (xs : List Nat) (y : Nat → Bool) :=
  Classical.choose (minimum (fun i ↦ errors xs (h i ∘ x) y) (Classical.choice (inferInstance : Nonempty H)))

noncomputable def Q [Nonempty H] (h : H → X → Bool) (x : Nat → X)
    (xs : List Nat) (y : Nat → Bool) :=
  errors xs (h (best h x xs y) ∘ x) y

theorem Q_le [Nonempty H] (h : H → X → Bool) (x : Nat → X)
    (xs : List Nat) (y : Nat → Bool) (i : H) :
    Q h x xs y ≤ errors xs (h i ∘ x) y :=
  Classical.choose_spec (minimum (fun j ↦ errors xs (h j ∘ x) y) (Classical.choice (inferInstance : Nonempty H))) i

def score (y : Nat → Bool) : History → Nat
  | [] => 0
  | .skip p :: rest => (if y p then 1 else 0) + score y rest
  | .probe p _ :: rest => (if y p then 0 else 1) + score y rest

def labels (r : Nat → Bool) (e : Env) (p : Nat) := Loss.label (r p) (e p)

theorem score_eq (r : Nat → Bool) (e : Env) (obs : History) :
    score (labels r e) obs = Trace.learner r e obs := by
  induction obs with
  | nil => rfl
  | cons o _ ih => cases o <;> simp only [score, Trace.learner, ih] <;> rfl

theorem replay (π : Policy) (r : Nat → Bool) (e : Env) (m : Nat)
    (hist : History) (xs : List Nat) :
    execute π (labels r e) (fun _ ↦ 0) m hist xs = execute π r e m hist xs := by
  induction m generalizing hist xs with
  | zero => rfl
  | succ m ih =>
    simp only [execute, ih]
    simp [labels, Loss.label]

def fixedLoss (xs : List Nat) (π : Policy) (y : Nat → Bool) :=
  score y (play xs π y (fun _ ↦ 0))

theorem fixedLoss_eq (xs : List Nat) (π : Policy) (r : Nat → Bool) (e : Env) :
    fixedLoss xs π (labels r e) = Trace.learner r e (play xs π r e) := by
  unfold fixedLoss play
  rw [replay, score_eq]


/-- A single labeling works before coins are drawn. Rows need only be represented
    on the public positions. The class may have arbitrary additional hypotheses. -/
theorem fixed_Q [Nonempty H] {I Coin : Type} (h : H → X → Bool) (x : Nat → X)
    (is : List I) (w : I → Nat) (Wpos : 0 < weighted is w (fun _ ↦ 1))
    (rows : I → Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (reprRow : ∀ i ∈ is, ∃ j, ∀ p ∈ xs, h j (x p) = rows i p)
    (coins : List Coin) (cw : Coin → Nat) (pol : Coin → Policy)
    (n k d cap : Nat) (hk : 0 < k)
    (uniform : ∀ i ∈ is, d ≤ min (2 * (hits (rows i) xs - (k-1))) (n - (k-1)))
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ xs →
      rowTail is w rows k s ≤ cap) :
    let Z := weighted is w (fun _ ↦ 1) * 4^xs.length
    let V := weighted coins cw (fun _ ↦ 1)
    ∃ y : Nat → Bool,
      Z * (2 * Q h x xs y * V) +
        d * (4^xs.length * weighted is w (fun _ ↦ 1) - 4^(k-1) * (cap * 4^xs.length)) * V ≤
      Z * (2 * weighted coins cw (fun c ↦ fixedLoss xs (pol c) y)) := by
  obtain ⟨i,hi,_,e,b⟩ := fixed_labels is w Wpos rows xs nd (fun _ ↦ 0)
    coins cw pol n k d cap hk uniform tail
  obtain ⟨j,hj⟩ := reprRow i hi
  refine ⟨labels (rows i) e, ?_⟩
  have eq : errors xs (h j ∘ x) (labels (rows i) e) = Trace.comparator (rows i) e xs := by
    unfold errors Trace.comparator
    congr 1
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply, hj p hp, labels]
  have q := Q_le h x xs (labels (rows i) e) j
  rw [eq] at q
  simp only [fixedLoss_eq]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 q))) _) b

end C12.Empirical
