import LeafTesting.UpperBound.Grid
namespace C12.Upper
open C12.Matrix Sampling

private theorem sum_add {α : Type} (l : List α) (f g : α → ℝ) :
    rs l (fun x ↦ f x + g x) = rs l f + rs l g := by
  induction l with
  | nil => simp [rs]
  | cons x xs ih =>
    simp only [rs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

private theorem sum_const {α : Type} (l : List α) (a : ℝ) :
    rs l (fun _ ↦ a) = l.length * a := by
  induction l with
  | nil => simp [rs]
  | cons x xs ih =>
    simp only [rs, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]; ring

private theorem grid_swap (ls : List (List Nat)) (js : List Nat) (f : List Nat → ℝ) :
    rs (ls.flatMap (fun l ↦ js.map (fun j ↦ j::l))) f =
      rs js (fun j ↦ rs ls (fun l ↦ f (j::l))) := by
  induction ls with
  | nil => simp [rs]
  | cons l ls ih =>
    have h (j : Nat) : rs (l::ls) (fun x ↦ f (j::x)) = f (j::l) + rs ls (fun x ↦ f (j::x)) := rfl
    simp only [h, sum_add]
    simp only [rs, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def] at ih ⊢
    rw [ih]

private theorem split_sum (T c : Nat) (hc : c ≤ T) (u v : ℝ) :
    rs (List.range T) (fun j ↦ if j < c then u else v) = c*u + (T-(c:ℝ))*v := by
  induction T, hc using Nat.le_induction with
  | base =>
    have q : (List.range c).map (fun j ↦ if j < c then u else v) =
        (List.range c).map (fun _ ↦ u) :=
      List.map_congr_left (fun _ h ↦ ite_eq_left (List.mem_range.mp h))
    simp only [sub_self, zero_mul, add_zero]
    unfold rs
    rw [q]
    simpa only [rs, List.length_range] using sum_const (List.range c) u
  | succ T hc ih =>
    simp only [rs, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ite_eq_right (Nat.not_lt_of_le hc), Nat.cast_succ] at ih ⊢
    rw [ih]; ring

theorem grid_add (T t : Nat) (ht : 0<T) (a : ℝ) (f : List Nat → ℝ) :
    gridAvg T t (fun l ↦ a + f l) = a + gridAvg T t f := by
  unfold gridAvg
  rw [sum_add _ (fun _ ↦ a) f, sum_const, draws_length, List.length_range, add_div]
  have pos : (0:ℝ) < ((T^t:Nat):ℝ) := by positivity
  rw [mul_div_cancel_left₀ _ pos.ne']

theorem grid_step (T t c : Nat) (ht : 0 < T) (hc : c ≤ T) (f : List Nat → ℝ)
    (u v : ℝ) (h : ∀ j ∈ List.range T, gridAvg T t (fun l ↦ f (j::l)) ≤ if j < c then u else v) :
    gridAvg T (t+1) f ≤ (c:ℝ)/T*u + (1-(c:ℝ)/T)*v := by
  let ls := draws (List.range T) t
  have pos : (0:ℝ) < ls.length := by unfold ls; rw [draws_length,List.length_range]; positivity
  have le : rs (List.range T) (fun j ↦ rs ls (fun l ↦ f (j::l))) ≤
      rs (List.range T) (fun j ↦ if j < c then u*ls.length else v*ls.length) := by
    apply List.sum_le_sum
    intro j hj
    rw [← ite_mul]
    exact (div_le_iff₀ pos).mp (h j hj)
  rw [split_sum T c hc] at le
  unfold gridAvg
  rw [draws_length, Nat.pow_succ, ← draws_length, List.length_range, Nat.cast_mul, draws, grid_swap]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le.trans
  change _ ≤ _ * ((ls.length:ℝ)*T)
  field_simp
  exact le_of_eq (by ring)

end C12.Upper
