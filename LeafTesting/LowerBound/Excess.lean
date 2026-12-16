import Init
namespace C12.Params

def margin (n : Nat) := (n+2)/2

theorem count_margin {n k m : Nat} (hk : 0 < k) (size : 4*k ≤ n) (marks : n ≤ 2*m) :
    margin n ≤ min (2 * (m - (k-1))) (n - (k-1)) := by
  unfold margin
  omega

def Excess (den T k V B L : Nat) :=
  B ≤ L ∧ (127*V)^2*(T*k) ≤ (den*(L-B))^2

theorem square_bound {n T k c V B L : Nat}
    (fu : T*k < 256*(n+1)^2) (ok : B ≤ L)
    (h : 127*margin n*V ≤ 256*c*(L-B)) : Excess (8192*c) T k V B L := by
  have hn : n+1 ≤ 2*margin n := by unfold margin; omega
  have lin : 127*V*(n+1) ≤ 512*c*(L-B) := by
    calc
      _ ≤ 127*V*(2*margin n) := Nat.mul_le_mul_left _ hn
      _ = 2*(127*margin n*V) := by ac_rfl
      _ ≤ 2*(256*c*(L-B)) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  refine ⟨ok,?_⟩
  calc
    _ ≤ (127*V)^2*(256*(n+1)^2) := Nat.mul_le_mul_left _ (Nat.le_of_lt fu)
    _ = (16*(127*V*(n+1)))^2 := by
      simp only [Nat.mul_pow, show 16^2 = 256 from rfl]
      ac_rfl
    _ ≤ (16*(512*c*(L-B)))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lin) _
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]

theorem excess_of_gain {n T k c V W B L G : Nat} (pos : 0 < W)
    (fu : T*k < 256*(n+1)^2)
    (gain : 127*margin n*V*W ≤ 128*c*G)
    (avg : W*(2*B)+G ≤ W*(2*L)) : Excess (8192*c) T k V B L := by
  have ok : B ≤ L := by
    have q := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) avg) pos
    omega
  apply square_bound fu ok
  have g : G ≤ W*(2*(L-B)) := by rw [Nat.mul_sub, Nat.mul_sub]; omega
  apply Nat.le_of_mul_le_mul_right _ pos
  exact Nat.le_trans gain (by
    have h := Nat.mul_le_mul_left (128*c) g
    rw [show 256*c*(L-B)*W = 128*c*(W*(2*(L-B))) by
      rw [show 256 = 128*2 from rfl]; ac_rfl]
    exact h)
end C12.Params
