import LeafTesting.Pointwise.Few
namespace C12.Elim
open Adaptive Protocol
noncomputable section

def noiseMean (xs : List Nat) (f : Env → ℕ) : ℝ :=
  (productSum xs (fun _ ↦ 0) f : ℝ) / 4^xs.length

variable (xs : List Nat) (π : Policy) (r : Rule) (nd : xs.Nodup)
include nd

theorem count_expectation :
    excess xs π r = noiseMean xs (fun e ↦ Counts.bCount r (play xs π r e)) +
      noiseMean xs (fun e ↦ Counts.cCount r (play xs π r e)) / 2 := by
  have h := adaptive_loss xs (fun _ ↦ 0) π r nd
  simp only [cost,Adaptive.add,scale] at h
  have k := congrArg (fun n : ℕ ↦ (n : ℝ)) h
  push_cast at k
  unfold excess noiseMean
  field_simp
  linarith only [k]

theorem zero_expectation :
    noiseMean xs (fun e ↦ zeros (play xs π r e)) =
    3/4 * noiseMean xs (fun e ↦ Counts.cCount r (play xs π r e)) := by
  have a := zero_mean xs (fun _ ↦ 0) π r nd
  have b := adaptive_loss xs (fun _ ↦ 0) π r nd
  simp only [cost,Adaptive.add,scale] at b
  have k := congrArg (fun n : ℕ ↦ (n : ℝ)) a
  have l := congrArg (fun n : ℕ ↦ (n : ℝ)) b
  push_cast at k l
  unfold noiseMean
  field_simp
  linarith only [k,l]

theorem zero_comparator :
    noiseMean xs (fun e ↦ Trace.comparator (fun _ ↦ false) e xs) = (xs.length:ℝ)/4 := by
  let a : Env := fun _ ↦ 0
  let f := fun (e : Env) p ↦ if false == Loss.label false (e p) then 0 else 1
  have eq (e : Env) (p : ℕ) : f e p = if e p == 3 then 1 else 0 := by
    by_cases z : e p = 3 <;> simp [f,Loss.label,z]
  have h := linear xs a xs f (fun _ _ ↦ 1) (by
    intro p hp
    simp only [eq]
    exact quarter xs a nd p hp (fun _ ↦ 1) (fun _ _ ↦ rfl))
  rw [productSum_constant] at h
  have s (l : List ℕ) : (l.map (fun _ ↦ (1:ℕ))).sum = l.length := by
    simp
  rw [s] at h
  have k := congrArg (fun n : ℕ ↦ (n : ℝ)) h
  push_cast at k
  change (productSum xs a (fun e ↦ (xs.map (f e)).sum) : ℝ) / 4^xs.length = _
  field_simp
  linarith only [k]

omit nd in
/-- A test of visible history just before probing p. A skipped or absent probe contributes zero. -/
def beforeProbe (p : ℕ) (W : History → ℕ) (e : Env) : ℕ → History → List ℕ → ℕ
  | 0,_,_ => 0
  | t+1,h,l =>
    if ne : l = [] then 0 else
      let d := π h l ne
      let j := d.1.val
      if d.2 then
        if j = p then W h
        else beforeProbe p W e t (.probe j (r j || e j == 3)::h) (l.erase j)
      else beforeProbe p W e t (.skip j::h) (l.erase j)

omit nd in
theorem before_stable (p : ℕ) (W : History → ℕ) (e : Env) (v : Fin 4)
    (t : ℕ) (h : History) (l : List ℕ) :
    beforeProbe π r p W (setNoise e p v) t h l = beforeProbe π r p W e t h l := by
  induction t generalizing h l with
  | zero => rfl
  | succ t ih =>
    simp only [beforeProbe]
    split
    · rfl
    next ne =>
      split
      · split
        · rfl
        next z => simp only [setNoise,z,↓reduceIte,ih]
      · exact ih _ _

theorem fresh_probe (p : ℕ) (hp : p ∈ xs) (neg : r p = false) (W : History → ℕ) :
    noiseMean xs (fun e ↦ if Loss.label (r p) (e p) then beforeProbe π r p W e xs.length [] xs else 0) =
      (1/4:ℝ) * noiseMean xs (fun e ↦ beforeProbe π r p W e xs.length [] xs) := by
  have u := quarter xs (fun _ ↦ 0) nd p hp (fun e ↦ beforeProbe π r p W e xs.length [] xs)
    (fun e v ↦ before_stable π r p W e v _ _ _)
  have k := congrArg (fun n : ℕ ↦ (n : ℝ)) u
  push_cast at k
  simp only [noiseMean,neg,Loss.label,Bool.false_or]
  field_simp
  linarith only [k]

end
end C12.Elim
