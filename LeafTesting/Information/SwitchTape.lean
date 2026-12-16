import LeafTesting.Information.PathRatio
namespace C12.Aux
open Protocol

/-- A common tape of independent quarter-coins, including unused entries for skips. -/
def tapes : ℕ → List (List (Fin 4))
  | 0 => [[]]
  | h+1 => [0,1,2,3].flatMap (fun b ↦ (tapes h).map (b :: ·))

def drive (r : ℕ → Bool) (m : Mode) : List (Fin 4) → ℕ → ℕ → Tree ℕ → History
  | [],_,_,_ => []
  | _::_,_,_,.stop => []
  | _::u,n,k,.skip x t => .skip x :: drive r m u n k t
  | b::u,n,k,.probe x l t =>
    let y := (active m n k && r x) || b == 3
    .probe x y :: drive r m u (n-1) (if r x then k-1 else k) (if y then t else l)

theorem tape_law (r : ℕ → Bool) (m : Mode) (h n k : ℕ) (t : Tree ℕ) (f : History → ℕ) :
    ((tapes h).map (fun u ↦ f (drive r m u n k t))).sum = law r m h n k t f := by
  induction h generalizing n k t f with
  | zero => simp [tapes,drive,law]
  | succ h ih =>
    have step (g : List (Fin 4) → ℕ) :
        ((tapes (h+1)).map g).sum =
        ((tapes h).map (fun u ↦ g (0::u))).sum + ((tapes h).map (fun u ↦ g (1::u))).sum +
        ((tapes h).map (fun u ↦ g (2::u))).sum + ((tapes h).map (fun u ↦ g (3::u))).sum := by
      simp [tapes,List.map_map,Function.comp_def,add_assoc]
    rw [step]
    cases t with
    | stop =>
      have e := ih n k .stop (fun _ ↦ f [])
      simp only [norm] at e
      simp only [drive,e,law,pow_succ]
      ring
    | skip x t =>
      simp only [drive,law,ih n k t (fun l ↦ f (.skip x::l))]
      ring
    | probe x l t =>
      let j := if r x then k-1 else k
      have a := ih (n-1) j l (fun w ↦ f (.probe x false::w))
      have b := ih (n-1) j t (fun w ↦ f (.probe x true::w))
      unfold j at a b
      cases e : active m n k && r x <;> simp [drive,law,e,a,b] <;> ring

theorem coupled_win (r : ℕ → Bool) (u : List (Fin 4)) (n k : ℕ) (t : Tree ℕ) :
    win r n k (drive r .aux u n k t) = win r n k (drive r .actual u n k t) := by
  induction u generalizing n k t with
  | nil => rfl
  | cons b u ih =>
    cases k with
    | zero => simp [win]
    | succ k =>
      cases n with
      | zero => simp [win,hits]
      | succ n =>
        cases t with
        | stop => rfl
        | skip x t => exact ih (n+1) (k+1) t
        | probe x l t =>
          have e (y : Bool) (h : History) :
              win r (n+1) (k+1) (.probe x y::h) = win r n (if r x then k else k+1) h := by
            cases z : r x <;> simp [win,hits,probePositions,z]
          simp only [drive,active,Nat.succ_sub_one,e]
          exact ih _ _ _

theorem switch_preserves (r : ℕ → Bool) (h n k : ℕ) (t : Tree ℕ) :
    law r .aux h n k t (win r n k) = law r .actual h n k t (win r n k) := by
  rw [← tape_law,← tape_law]
  simp only [coupled_win]

end C12.Aux
