import LeafTesting.Information.SwitchTape
namespace C12.Aux
open Protocol Adaptive

private theorem first_coord (xs : List ℕ) (nd : xs.Nodup) (p : ℕ) (pm : p ∈ xs)
    (a : Env) (f : Env → ℕ) :
    productSum xs a f = productSum (p::xs.erase p) a f := by
  obtain ⟨l,r,e,hl,_⟩ := nodup_split_at xs p pm nd
  subst xs
  rw [productSum_move_front _ _ _ hl,List.erase_append_right _ hl,List.erase_cons_head]

theorem actual_full (π : Policy) (r : ℕ → Bool) (h : ℕ) (hist : History)
    (xs : List ℕ) (nd : xs.Nodup) (len : xs.length = h) (a : Env)
    (n k : ℕ) (f : History → ℕ) :
    productSum xs a (fun e ↦ f (execute π r e h hist xs)) =
      law r .actual h n k (compile π h hist xs) f := by
  induction h generalizing hist xs a n k f with
  | zero => simp [List.length_eq_zero_iff.mp len,productSum,execute,law]
  | succ h ih =>
    have ne : xs ≠ [] := by intro z; simp [z] at len
    let p := (π hist xs ne).1.val
    have pm : p ∈ xs := (π hist xs ne).1.property
    have fresh : p ∉ xs.erase p := fun e ↦ (nd.mem_erase_iff.mp e).1 rfl
    have len' : (xs.erase p).length = h := by rw [List.length_erase_of_mem pm,len]; omega
    let k' := if r p then k-1 else k
    let F := fun o e ↦ f (o::execute π r e h (o::hist) (xs.erase p))
    let B := fun o ↦ law r .actual h (n-1) k' (compile π h (o::hist) (xs.erase p))
      (fun l ↦ f (o::l))
    have step (o : Observation) (v) : productSum (xs.erase p) (setNoise a p v) (F o) = B o :=
      ih (o::hist) _ (nd.erase p) len' (setNoise a p v) (n-1) k' (fun l ↦ f (o::l))
    rw [first_coord xs nd p pm]
    by_cases act : (π hist xs ne).2 = true
    · have e (z : Env) : f (execute π r z (h+1) hist xs) =
          if r p || z p == 3 then F (.probe p true) z else F (.probe p false) z := by
        simp only [execute,ne,↓reduceDIte,act,↓reduceIte,F,p]
        cases zz : (r (π hist xs ne).1.val || z (π hist xs ne).1.val == 3) <;> rfl
      have w (v : Fin 4) : productSum (xs.erase p) (setNoise a p v)
          (fun z ↦ f (execute π r z (h+1) hist xs)) =
          if r p || v == 3 then B (.probe p true) else B (.probe p false) := by
        simp_rw [e]
        rw [productSum_if_coordinate _ p fresh _ _ (F (.probe p false)) (F (.probe p true)),step,step]
        simp [setNoise]
      rw [productSum,sumFour,w,w,w,w]
      simp only [compile,ne,↓reduceDIte,act,↓reduceIte,law,active,Bool.true_and]
      cases z : r (π hist xs ne).1.val <;> simp [B,k',p,z] <;> ring
    · have ha : (π hist xs ne).2 = false := Bool.eq_false_iff.mpr act
      have w (v : Fin 4) : productSum (xs.erase p) (setNoise a p v)
          (fun z ↦ f (execute π r z (h+1) hist xs)) =
          law r .actual h n k (compile π h (.skip p::hist) (xs.erase p))
            (fun l ↦ f (.skip p::l)) := by
        simp only [execute,ne,↓reduceDIte,ha,Bool.false_eq_true,↓reduceIte]
        exact ih (.skip p::hist) _ (nd.erase p) len' (setNoise a p v) n k (fun l ↦ f (.skip p::l))
      rw [productSum,sumFour,w,w,w,w]
      simp only [compile,ne,↓reduceDIte,ha,Bool.false_eq_true,↓reduceIte,law,p]
      ring
end C12.Aux
