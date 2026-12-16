import LeafTesting.Marginal.PanelLists
namespace C12.Panels
open C12.Matrix Marginal
open scoped Classical
noncomputable section

abbrev Key (T : ℕ) := Finset (Fin T → Bool) × Finset (Fin T)

example (T : ℕ) : Fintype (Key T) := inferInstance

def key {T : ℕ} (s : Fin T → X) : Key T :=
  (Finset.univ.filter (fun v ↦ ∃ h : H, ∀ j, predict h (s j) = v j),
   Finset.univ.filter (fun j ↦ s j ∉ exhaustion (cutoff T)))

theorem key_err {T : ℕ} (s t : Fin T → X) (e : key s = key t) (h : H) :
    ∃ g : H, ∀ j, predict g (t j) = predict h (s j) := by
  have mem : (fun j ↦ predict h (s j)) ∈ (key s).1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,fun _ ↦ rfl⟩
  rw [e] at mem
  exact (Finset.mem_filter.mp mem).2

theorem key_envelope {T : ℕ} (d : ℕ) (s t : Fin T → X) (e : key s = key t) :
    envelope d T s = envelope d T t := by
  have eq : outsideCount T (exhaustion (cutoff T)) s =
      outsideCount T (exhaustion (cutoff T)) t := by
    apply Finset.sum_congr rfl
    intro j _
    have hm : j ∈ (key s).2 ↔ j ∈ (key t).2 := by rw [e]
    simp [key] at hm
    by_cases a : s j ∈ exhaustion (cutoff T) <;> by_cases b : t j ∈ exhaustion (cutoff T) <;>
      simp_all only [not_true_eq_false,not_false_eq_true,iff_false,iff_true,↓reduceIte]
  unfold envelope
  rw [eq]

end
end C12.Panels
