import LeafTesting.UpperBound.SeedLaw
namespace C12.Original
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] (P : ∀ i, Law (A i))

def bundle : Law (∀ i, A i) where
  w z := ∏ i, (P i).w (z i)
  nn z := Finset.prod_nonneg (fun i _ ↦ (P i).nn (z i))
  norm := by
    rw [← Fintype.prod_sum (fun i a ↦ (P i).w a)]
    simp [Law.norm]

theorem bundle_avg (i : I) (f : A i → ℝ) :
    (bundle P).avg (fun z => f (z i)) = (P i).avg f := by
  let g := fun (j : I) (x : A j) ↦ if e : j = i then f (e ▸ x) else 1
  have factor (z : ∀ i, A i) : (∏ j, g j (z j)) = f (z i) := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ ne
      simp [g,ne]
    · simp
  have eq : (bundle P).avg (fun z ↦ ∏ j, g j (z j)) = ∏ j, (P j).avg (g j) := by
    unfold Law.avg
    rw [Fintype.prod_sum]
    simp [bundle,Finset.prod_mul_distrib]
  simp only [factor] at eq
  rw [eq,Finset.prod_eq_single i]
  · simp [g]
  · intro j _ ne
    simp [g,ne,Law.avg,Law.norm]
  · simp

end
end C12.Original
