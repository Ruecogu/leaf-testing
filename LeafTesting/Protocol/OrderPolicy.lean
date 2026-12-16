import LeafTesting.Protocol.VisiblePolicy

namespace C12.OrderPolicy
open Protocol
variable {X : Type}

/-- Policy parameters (including the horizon and coin outcome) are fixed before inputs. -/
structure Online (X : Type) where
  choose : List X → History → Bool

structure PublicList (X : Type) where
  choose : List X → History → Bool

/-- Only the already arrived values, including the current one, are passed to the rule. -/
def toList (a : Online X) : PublicList X :=
  ⟨fun xs hist ↦ a.choose (xs.take (hist.length + 1)) hist⟩

def toPool (a : PublicList X) (xs : List X) : Policy
  | _, [], ne => False.elim (ne rfl)
  | hist, p :: _, _ => (⟨p, by simp⟩, a.choose xs hist)

/-- Direct fixed-order play for an arbitrary label vector, starting with any visible past. -/
def ordered (choose : History → Bool) (y : Nat → Bool) : History → List Nat → History
  | _, [] => []
  | hist, p :: ps =>
    if choose hist then .probe p (y p) :: ordered choose y (.probe p (y p) :: hist) ps
    else .skip p :: ordered choose y (.skip p :: hist) ps

def playOnline (a : Online X) (inputs : Nat → X) (y : Nat → Bool) (coords : List Nat) :=
  ordered (fun hist ↦ a.choose ((coords.take (hist.length + 1)).map inputs) hist) y [] coords

def playList (a : PublicList X) (inputs : Nat → X) (y : Nat → Bool) (coords : List Nat) :=
  ordered (a.choose (coords.map inputs)) y [] coords

theorem online_to_list (a : Online X) (inputs : Nat → X) (y : Nat → Bool)
    (coords : List Nat) :
    playOnline a inputs y coords = playList (toList a) inputs y coords := by
  simp [playOnline, playList, toList]

theorem ordered_positions (choose : History → Bool) (y : Nat → Bool) (hist : History)
    (coords : List Nat) : processed (ordered choose y hist coords) = coords := by
  induction coords generalizing hist with
  | nil => rfl
  | cons p ps ih => simp only [ordered]; split <;> simp only [processed, ih]

theorem list_to_pool_aux (a : PublicList X) (xs : List X)
    (row : Nat → Bool) (env : Nat → Fin 4) (hist : History) (coords : List Nat) :
    execute (toPool a xs) row env coords.length hist coords =
      ordered (a.choose xs) (fun p ↦ row p || env p == 3) hist coords := by
  induction coords generalizing hist with
  | nil => rfl
  | cons p ps ih =>
    simp [execute, toPool, ordered, ih]

/-- A zero generating row and a fixed table encode every deterministic label vector. -/
def encode (y : Nat → Bool) (p : Nat) : Fin 4 := if y p then 3 else 0

theorem list_to_pool (a : PublicList X) (inputs : Nat → X) (y : Nat → Bool)
    (coords : List Nat) :
    execute (toPool a (coords.map inputs)) (fun _ ↦ false) (encode y) coords.length [] coords =
      playList a inputs y coords := by
  have hy : (fun p ↦ false || encode y p == 3) = y := by
    funext p
    cases e : y p <;> simp [encode, e]
  rw [list_to_pool_aux, hy]
  rfl

theorem online_to_pool (a : Online X) (inputs : Nat → X) (y : Nat → Bool)
    (coords : List Nat) :
    execute (toPool (toList a) (coords.map inputs)) (fun _ ↦ false) (encode y)
      coords.length [] coords = playOnline a inputs y coords := by
  rw [list_to_pool, online_to_list]

theorem pool_positions (a : PublicList X) (xs : List X) (row : Nat → Bool)
    (env : Nat → Fin 4) (coords : List Nat) :
    processed (execute (toPool a xs) row env coords.length [] coords) = coords := by
  rw [list_to_pool_aux, ordered_positions]

end C12.OrderPolicy
