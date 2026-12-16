import LeafTesting.Probing.LeafCut

namespace C12.Aux
open Protocol

/-- Every continuation at the chosen probe, with either answer, belongs to the same leaf. -/
theorem cut_complete (r : ℕ → Bool) (n j : ℕ) (v : History) (x : ℕ) (y : Bool)
    (w : History) (a : hits r (probePositions v) = j)
    (b : (probePositions v).length < n) (c : r x = true) :
    cut r n j (v ++ .probe x y :: w) = some (v,x) := by
  induction v generalizing n j with
  | nil =>
    cases n with
    | zero => omega
    | succ n => simp [probePositions,hits] at a; simp [cut,c,← a]
  | cons o v ih =>
    cases o with
    | skip z =>
      simp only [List.cons_append,cut,ih n j a b]
      rfl
    | probe z f =>
      cases n with
      | zero => omega
      | succ n =>
        have h : (probePositions v).length < n := Nat.lt_of_succ_lt_succ b
        cases hz : r z with
        | false =>
          simp [probePositions,hits,hz] at a
          simp [cut,hz,ih n j a h,prependTip]
        | true =>
          have d : hits r (probePositions v) + 1 = j := by
            simpa [probePositions,hits,hz] using a
          rw [← d]
          simp [cut,hz,ih n _ rfl h,prependTip]

/-- Product of likelihood factors for the already observed portion of a successful leaf. -/
def seenFactor (r : ℕ → Bool) : History → ℕ
  | [] => 1
  | .skip _ :: v => seenFactor r v
  | .probe z f :: v => (if r z then (if f then 4 else 0) else 1) * seenFactor r v

theorem factor_at_cut (r : ℕ → Bool) (n j : ℕ) (v : History) (x : ℕ) (y : Bool)
    (w : History) (a : hits r (probePositions v) = j)
    (b : (probePositions v).length < n) (_c : r x = true) :
    ratio r n j (v ++ .probe x y :: w) = seenFactor r v := by
  have off (u : History) (m : ℕ) : ratio r m 0 u = 1 := by
    induction u generalizing m with
    | nil => rfl
    | cons o u ih =>
      cases o <;> cases m <;> simp [ratio,active,ih]
  induction v generalizing n j with
  | nil =>
    simp [probePositions,hits] at a
    rw [← a,off]; rfl
  | cons o v ih =>
    cases o with
    | skip z => exact ih n j a b
    | probe z f =>
      cases n with
      | zero => omega
      | succ n =>
        have h : (probePositions v).length < n := Nat.lt_of_succ_lt_succ b
        cases hz : r z with
        | false =>
          simp [probePositions,hits,hz] at a
          simp [ratio,hz,ih n j a h,seenFactor]
        | true =>
          have d : hits r (probePositions v) + 1 = j := by
            simpa [probePositions,hits,hz] using a
          rw [← d]
          simp [ratio,active,hz,ih n _ rfl h,seenFactor]

theorem tip_exact (r : ℕ → Bool) (h n j : ℕ) (t : Tree ℕ) (s : Tip) :
    law r .actual h n (j+1) t (tipTest r n j s) =
      seenFactor r s.1 * law (fun _ ↦ false) .ref h n j t (tipTest r n j s) := by
  have a : law r .actual h n (j+1) t (tipTest r n j s) =
      law r .aux h n j t (tipTest r n j s) := by
    rw [← tape_law,← tape_law]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    unfold tipTest
    rw [cut_tape]
  rw [a,density,← scale_law]
  apply law_on
  intro u _
  rcases s with ⟨v,x⟩
  by_cases e : cut r n j u = some (v,x)
  · obtain ⟨a,b,c,y,w,rfl⟩ := cut_spec r n j u v x e
    rw [factor_at_cut r n j v x y w a b c]
  · simp [e,tipTest]

end C12.Aux
