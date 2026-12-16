import LeafTesting.Probability.FinLaw
namespace C12.Original

private theorem single_mean (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (D : ℕ) (j : Fin D) :
    (iid (coin p lo hi) D).avg (fun x ↦ if x j then 1 else 0) = p := by
  let f := fun (i : Fin D) (a : Bool) ↦ if i = j then (if a then (1:ℝ) else 0) else 1
  have eq (x : Fin D → Bool) : (∏ i, f i (x i)) = if x j then 1 else 0 := by
    rw [Finset.prod_eq_single j]
    · simp [f]
    · intro i _ ne; simp [f,ne]
    · simp
  have a := iid_factor (coin p lo hi) D f
  simp only [eq] at a
  rw [a,Finset.prod_eq_single j]
  · simp [Law.avg,coin,f]
  · intro i _ ne; simp [Law.avg,coin,f,ne]
  · simp

theorem fixed_mean (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (D : ℕ) (s : Finset (Fin D)) :
    (iid (coin p lo hi) D).avg (fun x ↦ ((s.filter (fun j ↦ x j = true)).card : ℝ)) =
      s.card*p := by
  have eq (x : Fin D → Bool) : ((s.filter (fun j ↦ x j = true)).card : ℝ) =
      ∑ j ∈ s, if x j then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]; simp
  simp only [eq]
  unfold Law.avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ j ∈ s, (iid (coin p lo hi) D).avg (fun x ↦ if x j then 1 else 0)) = _
  simp [single_mean]

theorem fixed_mean_le (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (D n : ℕ) (s : Finset (Fin D))
    (hs : s.card ≤ n) :
    (iid (coin p lo hi) D).avg (fun x ↦ ((s.filter (fun j ↦ x j = true)).card : ℝ)) ≤
      n*p := by
  rw [fixed_mean]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) lo

theorem fixed_balance {T k n : ℕ} (r : Params.Ready T k n) :
    let p := Real.sqrt ((k:ℝ)/T)/16
    (k:ℝ)/512 ≤ n*p ∧ n*p ≤ (k:ℝ)/256 ∧ (p*T)^2 = T*(k:ℝ)/256 := by
  intro p
  have tp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by have := r.large; omega)
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := r.hk; have := r.size; omega)
  have hp : 0 ≤ p := by unfold p; positivity
  have sq : p^2 = k/(256*(T:ℝ)) := by
    unfold p
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have eq : 256 * p^2 * T = k := by rw [sq]; field_simp
  have bal : (p*T)^2 = T*(k:ℝ)/256 := by rw [← eq]; ring
  have fl : 256*(n:ℝ)^2 ≤ (T:ℝ)*k := by exact_mod_cast r.fl
  have fu : (T:ℝ)*k < 256*((n:ℝ)+1)^2 := by exact_mod_cast r.fu
  have a : (n:ℝ) ≤ p*T := le_of_sq_le_sq (by linarith only [bal,fl]) (by positivity)
  have b : p*T ≤ (n:ℝ)+1 := le_of_sq_le_sq (by linarith only [bal,fu]) (by positivity)
  have c : p*T ≤ 2*n := by linarith only [np,b]
  exact ⟨by linarith only [eq,mul_le_mul_of_nonneg_right c hp],
    by linarith only [eq,mul_le_mul_of_nonneg_right a hp],bal⟩

end C12.Original
