import LeafTesting.Information.Leakage
namespace C12.Aux
open Protocol
inductive Mode | actual | aux | ref
def active : Mode → Nat → Nat → Bool
  | .actual,_,_ => true
  | .aux,_+1,_+1 => true
  | _,_,_ => false

def law (r : Nat → Bool) (m : Mode) :
    Nat → Nat → Nat → Tree Nat → (History → Nat) → Nat
  | 0,_,_,_,f => f []
  | h+1,_,_,.stop,f => 4^(h+1)*f []
  | h+1,n,k,.skip p t,f => 4*law r m h n k t (fun l => f (.skip p::l))
  | h+1,n,k,.probe p z o,f =>
    let k' := if r p then k-1 else k
    let a := law r m h (n-1) k' o (fun l => f (.probe p true::l))
    if active m n k && r p then 4*a else
      3*law r m h (n-1) k' z (fun l => f (.probe p false::l)) + a

def win (r : Nat → Bool) (n k : Nat) (l : History) : Nat :=
  if k ≤ hits r ((probePositions l).take n) then 1 else 0

theorem norm (r : Nat → Bool) (m : Mode) (h n k : Nat) (t : Tree Nat) (c : Nat) :
    law r m h n k t (fun _ => c) = 4^h*c := by
  induction h generalizing n k t with
  | zero => simp [law]
  | succ h ih =>
    cases t <;> simp [law,ih,pow_succ] <;> (try split) <;> ring
end C12.Aux
