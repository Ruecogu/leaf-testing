import LeafTesting.Foundations.Draws

namespace C12.Sampling

def okList (is : List Nat) (rows : Nat → Nat → Bool) (m : Nat) (xs : List Nat) : Bool :=
  decide xs.Nodup && is.all (fun i ↦ decide (m < hits (rows i) xs))

theorem union_good (samples : List (List Nat)) (is : List Nat) (rows : Nat → Nat → Bool)
    (m B : Nat)
    (per : ∀ i ∈ is, total samples (fun xs ↦ if hits (rows i) xs ≤ m then 1 else 0) ≤ B) :
    samples.length ≤ total samples (fun xs ↦ if okList is rows m xs then 1 else 0) +
      total samples (fun xs ↦ if xs.Nodup then 0 else 1) + is.length * B := by
  induction is with
  | nil =>
    clear per
    induction samples with
    | nil => exact Nat.zero_le _
    | cons xs rest ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      by_cases h : xs.Nodup <;> simp [okList,h] at ih ⊢ <;> omega
  | cons i is ih =>
    have prev := ih (fun j hj ↦ per j (List.mem_cons_of_mem i hj))
    have curr := per i (by simp)
    have step : total samples (fun xs ↦ if okList is rows m xs then 1 else 0) ≤
        total samples (fun xs ↦ if okList (i::is) rows m xs then 1 else 0) +
          total samples (fun xs ↦ if hits (rows i) xs ≤ m then 1 else 0) := by
      clear prev curr ih per
      induction samples with
      | nil => exact Nat.zero_le _
      | cons xs rest h =>
        have point : (if okList is rows m xs then 1 else 0) ≤
            (if okList (i::is) rows m xs then 1 else 0) +
              (if hits (rows i) xs ≤ m then 1 else 0) := by
          by_cases bad : hits (rows i) xs ≤ m
          · rw [ite_eq_left bad]
            split <;> omega
          · have good : m < hits (rows i) xs := by omega
            simp [okList, List.all_cons,good,bad]
        simp only [total, List.map_cons, List.sum_cons] at h ⊢
        omega
    rw [List.length_cons, Nat.succ_mul]
    omega

end C12.Sampling
