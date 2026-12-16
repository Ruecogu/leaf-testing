import LeafTesting.UpperBound.OnlineExperts
import LeafTesting.Marginal.DualCover

namespace C12.Panels
open C12.Matrix Upper

def indexed (l : List (X × Bool)) : List (ℕ × Bool) :=
  l.zipIdx.map (fun z => (z.2,z.1.2))

theorem index_map (l : List (X × Bool)) :
    (indexed l).map Prod.fst = List.range l.length := by
  apply List.ext_getElem
  · simp [indexed]
  intro j hj hk
  simp [indexed]

theorem index_labels (l : List (X × Bool)) :
    (indexed l).map Prod.snd = l.map Prod.snd := by
  apply List.ext_getElem
  · simp [indexed]
  intro j hj hk
  simp [indexed]

theorem index_error (l : List (X × Bool)) (b : ℕ → Bool) (h : H)
    (hb : ∀ j : ℕ, (hj : j < l.length) → b j = predict h l[j].1) :
    ((indexed l).map (fun z => mistake (b z.1) z.2)).sum =
      (l.map (fun z => mistake (predict h z.1) z.2)).sum := by
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [indexed]
  intro j hj hk
  have hj' : j < l.length := by simpa using hk
  simp [indexed,hb j hj']

end C12.Panels
