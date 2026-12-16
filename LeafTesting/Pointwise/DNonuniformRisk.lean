import LeafTesting.Pointwise.DNonuniformCore
namespace C12.Matrix.Ber.Delayed
open C12.Star MeasureTheory Protocol Filter Adaptive Elim
noncomputable section

private theorem keep (cs : List Rule) (hist : History) :
    survivors cs hist ⊆ cs := by
  induction hist with
  | nil => exact List.Subset.refl _
  | cons o l ih =>
    cases o with
    | skip => exact ih
    | probe p y =>
      cases y
      · intro f hf
        exact ih (List.mem_filter.mp hf).1
      · exact ih

private theorem avoid (cs : List Rule) (m : Rule) (e : Env) (hist : History) (xs : List ℕ)
    (disj : ∀ p ∈ xs, m p = true → ∀ f ∈ cs, f p = false) :
    hits m (probePositions (execute (policy cs) (fun _ => false) e xs.length hist xs)) = 0 := by
  induction xs generalizing hist with
  | nil => rfl
  | cons p ps ih =>
    have tail := fun h => ih h (fun i v => disj i (by simp [v]))
    simp only [List.length_cons,execute,List.cons_ne_nil,↓reduceDIte,policy,List.erase_cons_head]
    split
    next ask =>
      have no : m p = false := by
        obtain ⟨f,h,g⟩ := List.any_eq_true.mp ask
        exact Bool.eq_false_iff.mpr (fun a => by rw [disj p (by simp) a f (keep cs hist h)] at g; contradiction)
      simp only [probePositions,hits,List.filter_cons,no,Bool.false_eq_true,↓reduceIte]
      exact tail _
    next => exact tail _

theorem delayed_cost (a : ℕ → H) (x : ℕ → X) (h : ℕ → H)
    (pos : ∀ i j, predict (h i) (x j) = decide (i = j))
    (off : ∀ j i, i < j+1 → predict (a i) (x j) = false) (j T : ℕ) :
    T * (1/2:ℝ)^(j+1) ≤ D T (geom.map x) (Measure.dirac ()) (learn a (j+1)) (h j) := by
  let A := learn a (j+1)
  let μ : Measure Unit := Measure.dirac ()
  let π := onStar x T A
  let b := experiment T extIndex π
  have hp (s) : DecisionFibers (fun p => MeasurableSet {ω | p ω}) (π s) := legal a _ _
  have eq : risk x T μ A (h j) = ∫ w, charge T b (mark b j) w ∂joint T μ := by
    have row : (fun z : Space T Unit => predict (h j) ∘ x ∘ extIndex z.coin.1) = mark b j := by
      funext z p
      exact pos j _
    rw [← row]
    exact (charge_integral T extIndex π hp (trialLaw μ geom T)
      (fun s => predict (h j) ∘ x ∘ extIndex s)).symm
  have reg := regular T μ π hp
  rw [← risk_eq_D x T μ A (legal a _) (h j),eq,← geom_point,← (reg.moments j).2.1]
  apply integral_mono (reg.moments j).1 (reg.ic j)
  intro w
  unfold count charge
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [mul_comm]
  suffices 2 * hits (mark b j w) (List.range T) ≤
      Adaptive.cost (mark b j w) (play (List.range T) (b.rule w) (mark b j w) (b.noise w)) from by
    exact_mod_cast this
  apply star_cost
  apply avoid
  intro p v hit f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  have e : j = extIndex w.coin.1 p := of_decide_eq_true hit
  simp [advice,List.mem_range.mp v,← e,off j i (List.mem_range.mp hi)]

end
end C12.Matrix.Ber.Delayed
