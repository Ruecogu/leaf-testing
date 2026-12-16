import LeafTesting.Construction.MatrixLaw
namespace C12.Matrix
open Params Sampling
abbrev Row := Nat → Bool
abbrev Mat := Nat → Row
def rowLaw (T n : Nat) (cs : List Nat) := iid (bit T (2*n)) (fun _ ↦ false) cs
def matLaw (T n : Nat) (cs rs : List Nat) := iid (rowLaw T n cs) (fun _ _ ↦ false) rs

theorem bit_mass {T k n : Nat} (p : Ready T k n) (big : Huge T) :
    (bit T (2*n)).mass = T := by
  have := (sizes p big).2.2
  simp [Law.mass,bit]; omega

theorem row_mass {T k n : Nat} (p : Ready T k n) (big : Huge T) (cs : List Nat) :
    (rowLaw T n cs).mass = T^cs.length := by rw [rowLaw,mass_iid,bit_mass p big]

theorem full_prod {A : Type} (P : Law A) (pos : 0 < P.mass) (x : Nat → A) (f : A → Nat)
    (is : List Nat) (nd : is.Nodup) :
    (iid P x is).E (fun z ↦ prod f z is) = (P.E f)^is.length := by
  have h := product_law P x f is is nd nd (fun _ h ↦ h)
  rw [mass_iid, Nat.mul_comm ((P.E f)^is.length)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos pos) h
end C12.Matrix
