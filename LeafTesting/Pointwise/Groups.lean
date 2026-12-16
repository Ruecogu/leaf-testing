import LeafTesting.LowerBound.RealRate
namespace C12.Elim

variable {α : Type} [DecidableEq α]

noncomputable def frequent (xs : List Nat) (x : Nat → α) (s : ℝ) : Finset α :=
  (xs.map x).toFinset.filter (fun i => s < ((xs.map x).count i : ℝ))

private theorem sum_freq (xs : List Nat) (x : Nat → α) (A : Finset α) :
    (∑ i ∈ A, ((xs.map x).count i : ℝ)) =
    ((xs.filter (fun p => decide (x p ∈ A))).length : ℝ) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib, ih, List.filter_cons]
    by_cases hp : x p ∈ A <;> simp [hp]

theorem groups (xs : List Nat) (x : Nat → α) (h : α → Bool) (s : ℝ) (hs : 0 < s) :
    (frequent xs x s).card * s ≤ (xs.length : ℝ) ∧
    ((xs.filter (fun p => h (x p) && decide (x p ∉ frequent xs x s))).length : ℝ) ≤
      ((xs.map x).toFinset.filter (fun i => h i = true)).card * s := by
  let F := frequent xs x s
  let H := (xs.map x).toFinset.filter (fun i => h i = true)
  constructor
  · calc
      _ = ∑ _i ∈ F, s := by simp [F]
      _ ≤ ∑ i ∈ F, ((xs.map x).count i : ℝ) :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
      _ ≤ _ := by rw [sum_freq]; exact_mod_cast List.length_filter_le _ _
  · have e : xs.filter (fun p => h (x p) && decide (x p ∉ frequent xs x s)) =
        xs.filter (fun p => decide (x p ∈ H \ F)) := by
      apply List.filter_congr
      intro p hp
      have hx : x p ∈ (xs.map x).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
      simp [H,F,hx]
    rw [e, ← sum_freq]
    calc
      _ ≤ ∑ _i ∈ H \ F, s := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
        exact le_of_not_gt (fun ht => b (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1, ht⟩))
      _ = ((H \ F).card : ℝ) * s := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card Finset.sdiff_subset)) hs.le

end C12.Elim
