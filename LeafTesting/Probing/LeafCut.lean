import LeafTesting.Information.TranscriptFano

namespace C12.Aux
open Protocol
open scoped Classical
noncomputable section

/-- A success records the observations already read and the next position, without its bit.
    The counter j is the number of marked bits still allowed before success. -/
abbrev Tip := History × ℕ

def prependTip (a : Observation) (s : Option Tip) :=
  s.map fun z ↦ (a :: z.1, z.2)

def cut (r : ℕ → Bool) : ℕ → ℕ → History → Option Tip
  | _, _, [] => none
  | n, j, .skip x :: u => prependTip (.skip x) (cut r n j u)
  | 0, _, .probe _ _ :: _ => none
  | n+1, j, .probe x y :: u =>
    if r x && j == 0 then some ([], x)
    else prependTip (.probe x y) (cut r n (if r x then j-1 else j) u)

theorem cut_win (r : ℕ → Bool) (n j : ℕ) (u : History) :
    (if (cut r n j u).isSome then 1 else 0) = win r n (j+1) u := by
  induction u generalizing n j with
  | nil => simp [win,cut,hits,probePositions]
  | cons a u ih =>
    cases a with
    | skip x => simpa [cut,prependTip,win,probePositions] using ih n j
    | probe x y =>
      cases n with
      | zero => simp [cut,win,hits]
      | succ n =>
        cases hx : r x
        · simpa [cut,prependTip,win,hits,probePositions,hx] using ih n j
        · cases j with
          | zero => simp [cut,win,hits,probePositions,hx]
          | succ j => simpa [cut,prependTip,win,hits,probePositions,hx] using ih n j

theorem cut_tape (r : ℕ → Bool) (u : List (Fin 4)) (n j : ℕ) (t : Tree ℕ) :
    cut r n j (drive r .actual u n (j+1) t) = cut r n j (drive r .aux u n j t) := by
  induction u generalizing n j t with
  | nil => rfl
  | cons b u ih =>
    cases t with
    | stop => rfl
    | skip x t => simp only [drive,cut,ih]
    | probe x l t =>
      cases n with
      | zero => simp [drive,cut]
      | succ n =>
        cases hx : r x <;> cases j <;> simp [drive,cut,active,hx,ih]

theorem cut_spec (r : ℕ → Bool) (n j : ℕ) (u : History) (v : History) (x : ℕ)
    (e : cut r n j u = some (v,x)) :
    hits r (probePositions v) = j ∧ (probePositions v).length < n ∧
    r x = true ∧ ∃ y w, u = v ++ .probe x y :: w := by
  induction u generalizing n j v with
  | nil => simp [cut] at e
  | cons a u ih =>
    cases a with
    | skip z =>
      simp [cut,prependTip] at e
      obtain ⟨l,h,rfl⟩ := e
      obtain ⟨A,B,C,y,w,rfl⟩ := ih n j l h
      exact ⟨A,B,C,y,w,rfl⟩
    | probe z c =>
      cases n with
      | zero => simp [cut] at e
      | succ n =>
        rw [cut] at e
        split at e
        next h =>
          simp at h e
          obtain ⟨rfl,rfl⟩ := e
          exact ⟨by simp [hits,probePositions,h.2],by simp [probePositions],h.1,c,u,rfl⟩
        next h =>
          simp [prependTip] at e
          obtain ⟨l,eq,rfl⟩ := e
          obtain ⟨A,B,C,y,w,rfl⟩ := ih n _ l eq
          refine ⟨?_,Nat.succ_lt_succ B,C,y,w,rfl⟩
          unfold hits at *
          cases hz : r z <;> simp [probePositions,hz] at A h ⊢ <;> omega

def tipTest (r : ℕ → Bool) (n j : ℕ) (s : Tip) (u : History) :=
  if cut r n j u = some s then 1 else 0

theorem cut_bound (r : ℕ → Bool) (h n j : ℕ) (t : Tree ℕ) (s : Tip) :
    law r .actual h n (j+1) t (tipTest r n j s) ≤
      4^j * law (fun _ ↦ false) .ref h n j t (tipTest r n j s) := by
  apply le_trans _ (ratio_dom r h n j t (tipTest r n j s))
  rw [← tape_law,← tape_law]
  simp only [tipTest,cut_tape,le_refl]

def tips (r : ℕ → Bool) (h n j : ℕ) (t : Tree ℕ) : Finset Tip :=
  ((leaves h t).filterMap (cut r n j)).toFinset

theorem cut_partition (r g : ℕ → Bool) (m : Mode) (h n j b : ℕ) (t : Tree ℕ) :
    (∑ s : ↥(tips r h n j t), law g m h n b t (tipTest r n j s.val)) =
      law g m h n b t (win r n (j+1)) := by
  rw [law_sum]
  apply law_on
  intro u hu
  rw [← cut_win]
  cases e : cut r n j u with
  | none => simp [tipTest,e]
  | some z =>
    have hz : z ∈ tips r h n j t := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨u,hu,e⟩)
    let a : ↥(tips r h n j t) := ⟨z,hz⟩
    have eq (s : ↥(tips r h n j t)) : tipTest r n j s.val u = if a = s then 1 else 0 := by
      simp [tipTest,e,Subtype.ext_iff,a]
    simp [eq]

theorem cut_sum (r : ℕ → Bool) (h n j : ℕ) (t : Tree ℕ) :
    law r .actual h n (j+1) t (win r n (j+1)) ≤
      4^j * law (fun _ ↦ false) .ref h n (j+1) t (win r n (j+1)) := by
  rw [ref_same (fun _ ↦ false) h n j (j+1),← cut_partition,← cut_partition,Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ ↦ cut_bound r h n j t s.val

open Probe C12.Matrix Sampling

theorem leaf_row (r : ℕ → Bool) (xs : List ℕ) (nd : xs.Nodup) (π : Policy)
    (n k : ℕ) (hk : 0 < k) :
    chance xs n k π r r ≤ 4^(k-1) * chance xs n k π r (fun _ ↦ false) := by
  cases k with
  | zero => omega
  | succ j =>
    have a : (law r .actual xs.length n (j+1) (compile π xs.length [] xs)
        (win r n (j+1)):ℝ) / 4^xs.length = chance xs n (j+1) π r r := by
      rw [← actual_full π r xs.length [] xs nd rfl (fun _ ↦ 0)]
      simp only [chance,rs_cast,noises,noise_total,noise_length,Nat.cast_pow,Nat.cast_ofNat]
      rfl
    rw [← a,← reference_event r xs nd,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast cut_sum r xs.length n j (compile π xs.length [] xs)

end
end C12.Aux
