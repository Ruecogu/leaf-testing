import LeafTesting.UpperBound.SeedLaw
import LeafTesting.UpperBound.OnlineExperts
namespace C12.Panels
open Experts Original Upper
noncomputable section
inductive Plan where
  | done
  | skip (next : Plan)
  | ask (no yes : Plan)

def play : Plan → List Bool → List Bool
  | _, [] => []
  | .done, _::_ => []
  | .skip t, _::ys => false :: play t ys
  | .ask l r, y::ys => true :: play (if y then r else l) ys

def cost : List Bool → List Bool → ℝ
  | y::ys, a::as => mistake a y + cost ys as
  | _,_ => 0

structure Draw where
  A : Type
  fin : Fintype A
  law : @Law A fin
  tree : A → Plan
attribute [instance] Draw.fin

def emptyDraw : Draw := ⟨Unit,inferInstance,⟨fun _ => 1,fun _ => by simp,by simp⟩,fun _ => .done⟩
def combine (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (L R S : Draw) : Draw where
  A := (L.A × R.A) ⊕ S.A
  fin := inferInstance
  law := (L.law.pair R.law).branch S.law p hp
  tree := Sum.elim (fun z => .ask (L.tree z.1) (R.tree z.2)) (fun z => .skip (S.tree z))

def eval (D : Draw) (ys : List Bool) (f : List Bool → ℝ) :=
  D.law.avg (fun z => f (play (D.tree z) ys))
theorem combine_eval (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (L R S : Draw)
    (y : Bool) (ys : List Bool) (f : List Bool → ℝ) :
    eval (combine p hp L R S) (y::ys) f =
    p*eval (if y then R else L) ys (fun t => f (true::t)) +
    (1-p)*eval S ys (fun t => f (false::t)) := by
  unfold eval
  refine ((L.law.pair R.law).branch_avg S.law p hp
    (fun z => f (play ((combine p hp L R S).tree z) (y::ys)))).trans ?_
  cases y
  · exact congrArg (fun v => p*v + (1-p)*S.law.avg (fun z => f (false::play (S.tree z) ys)))
      (L.law.pair_left R.law (fun z => f (true::play (L.tree z) ys)))
  · exact congrArg (fun v => p*v + (1-p)*S.law.avg (fun z => f (false::play (S.tree z) ys)))
      (L.law.pair_right R.law (fun z => f (true::play (R.tree z) ys)))

variable {A W : Type} (a : Algorithm A W)
def sample : List A → W → Draw
  | [], _ => emptyDraw
  | x::xs, w => combine (a.prob w x) (a.legal w x)
    (sample xs (a.probe w x false)) (sample xs (a.probe w x true)) (sample xs (a.skip w x))

def kernel : List (A × Bool) → W → (List Bool → ℝ) → ℝ
  | [], _, f => f []
  | (x,y)::l,w,f => a.prob w x * kernel l (a.probe w x y) (fun t => f (true::t)) +
      (1-a.prob w x) * kernel l (a.skip w x) (fun t => f (false::t))

theorem sample_eq (l : List (A × Bool)) (w : W) (f : List Bool → ℝ) :
    eval (sample a (l.map Prod.fst) w) (l.map Prod.snd) f = kernel a l w f := by
  induction l generalizing w f with
  | nil => simp [eval,Law.avg,play,kernel,← Finset.sum_mul,Law.norm]
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    cases y <;> simp only [List.map_cons,sample,combine_eval,kernel,ite_true,Bool.false_eq_true,
      ite_false,ih]

theorem kernel_cost (l : List (A × Bool)) (w : W) (c : ℝ) :
    kernel a l w (fun t => c + cost (l.map Prod.snd) t) = c + expected a l w := by
  induction l generalizing c w with
  | nil => simp [kernel,expected,cost]
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    simp only [List.map_cons,kernel,cost,← add_assoc,ih,expected]
    ring

theorem sample_cost (l : List (A × Bool)) (w : W) :
    eval (sample a (l.map Prod.fst) w) (l.map Prod.snd) (cost (l.map Prod.snd)) = expected a l w := by
  rw [sample_eq]
  simpa using kernel_cost a l w 0
end
end C12.Panels
