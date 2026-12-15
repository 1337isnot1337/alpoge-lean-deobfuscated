import RationalAbc.LocalEstimate.SlotTests
import RationalAbc.LocalEstimate.SlotSource
import RationalAbc.FiniteBoxLaw

/-!
# A source for the path from one witness lift

This specializes the two source requirements in P.M40186:68–98 to a
slot of length one. The archive uses the general representative package
of P.M97351:233–238. Here the support is a singleton, so we can start
with the single lift of P.M32193:14–57 instead.

Choose a permutation aligning the canonical sample with the active
coordinate before choosing a prime. For every permutation reindexing
in both directions we assume a global object of equal degree with the
stated distance identity. We also assume the DifferenceEntropy bound.
The result supplies the source bounds and the input to the node
comparison, without assuming a general theorem on tuple lifts.
-/

noncomputable section
open scoped NNReal Real
open MeasureTheory ProbabilityTheory
namespace RationalAbcReading.Preliminary.Selection
open IntegerFrame ResidueSampling LocalGeometry.PrimeCosts.Congruence
open LocalEstimate UniformTransfer WeightedCount.Support

variable {σ : Type} [Fintype σ] {A : ArithmeticData} {L : Levels.Geometry A}
  {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ} {b C Q : ℕ}
  {l : T.ι} {s : WittCoordIdx T.dep → ℝ≥0}

/-- Variation ≤ 0 from the product box law gives the box test on each row. -/
theorem BoxTuple.coordinate {X : Experiment} {h : X = Coordinates.experiment}
    {Z : σ → X.Ω → ℤ} {z : σ → ℝ} (box : BoxTuple h Z z)
    (hJ : 0 ≤ J) (i : σ) : X.BoxTest J (z i) (Z i) := by
  subst X
  have loc : ∀ i, Coordinates.IsLocal (Z i) := box.1
  refine ⟨loc i, fun U => ?_⟩
  let μ := Measure.pi fun j => boxLaw (z j)
  have law : μ.map (fun w => w i) = boxLaw (z i) :=
    (measurePreserving_eval (fun j => boxLaw (z j)) i).map_eq
  have event : μ.real ((fun w => w i) ⁻¹' U) = boxFraction (z i) U := by
    rw [← map_measureReal_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
      law, Coordinates.boxLaw_event]
  have bound := (abs_sub_le_variation
    (Coordinates.measure.map fun ω j => Z j ω) μ ((fun w => w i) ⁻¹' U)).trans box.2
  rw [map_measureReal_apply (Coordinates.IsLocal.tuple loc).measurable MeasurableSet.of_discrete,
    event] at bound
  exact bound.trans (by positivity)

theorem slot_indicator (hn : 0 < T.n) (hl : T.dep l = 1) (digit : WittCoordIdx T.dep)
    (slot : slotOf digit = l) (indicator : ∀ β, s β = if slotOf β = l then 1 else 0) :
    weights (n := T.n) T.dep s 0 = Pi.single ((digit, false), ⟨0, hn⟩) 1 := by
  let a := weights (n := T.n) T.dep s 0
  let x : Label T.dep × Fin T.n := ((digit, false), ⟨0, hn⟩)
  have depth : depthOf digit = 0 := by
    have lt : depthOf digit < T.dep (slotOf digit) := digit.2
    rw [slot, hl] at lt
    omega
  have unit : a x = 1 := by simp [a, x, weights, depth, indicator, slot]
  have total : ∑ i, (a i : ℝ) = 1 := (slot_weights hn hl digit slot indicator).1
  have others : ∑ i ∈ Finset.univ.erase x, (a i : ℝ) = 0 := by
    have eq := Finset.sum_erase_add _ (fun i => (a i : ℝ)) (Finset.mem_univ x)
    rw [total, unit, NNReal.coe_one] at eq
    linarith
  change a = Pi.single x 1
  funext i
  by_cases same : i = x
  · rw [same, unit, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne same]
  have vanishes := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (a i).2).1 others i
    (Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩)
  exact NNReal.eq vanishes

theorem source_from_slot (pre : Preconditions S b C J t Q)
    (h : fromArithmetic A = Coordinates.experiment) (model : Levels.LocalModel L)
    (entropy : DifferenceEntropy S model) (Z : Label T.dep → A.Ω → ℤ) (z : Label T.dep → ℝ)
    (box : BoxTuple h Z z) (hz : ∀ i, z i ∈ S.sizes)
    (hl : T.dep l = 1) (digit : WittCoordIdx T.dep) (slot : slotOf digit = l)
    (indicator : ∀ β, s β = if slotOf β = l then 1 else 0)
    (motion : ∀ r : Equiv.Perm A.Ω, Reindexes h r → Reindexes h r.symm →
      let j : Fin T.n := ⟨0, pre.positive⟩
      let y := S.lift (z (digit, false)) j
      ∃ source, A.degree source = A.degree y ∧
        ∀ P ∈ S.primes, ∀ E : A.Ω → ZMod ((P : ℕ) ^ T.n), A.uniform E →
          A.distance P (A.reduce P source)
              (S.ζ P (fun _ : Unit => E ∘ r) (Pi.single ((), j) 1)) =
            A.distance P (A.reduce P y) (S.ζ P (fun _ : Unit => E) (Pi.single ((), j) 1))) :
    ∃ source, A.degree source ≤ weightedReference S z (weights T.dep s 0) +
        (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J ∧
      A.degree source ≤ J ^ (5 / 4 : ℝ) ∧
      CloseOn S Z (weights T.dep s 0) source ((S.lam : ℝ) / (Q : ℝ) ^ 60)
        (100 * tolerance J) (J ^ 6) := by
  let i := (digit, false)
  let j : Fin T.n := ⟨0, pre.positive⟩
  have jp : 0 ≤ J := by linarith [pre.scale.J_large]
  have base := Coordinates.canonical_box_test h jp (S.sizes_nonneg _ (hz i))
  obtain ⟨r, hr, hi, align⟩ := Experiment.align_box h base (box.coordinate jp i)
  obtain ⟨source, moved, acts⟩ := motion r hr hi
  obtain ⟨upper, cap⟩ := slot_source_bounds pre z hz hl digit slot indicator moved
  refine ⟨source, upper, cap, ?_⟩
  rw [slot_indicator pre.positive hl digit slot indicator]
  refine close_of_active_test pre h model entropy Z i j source ?_
  intro P hp
  obtain ⟨E, coupled, close⟩ := (S.lift_spec _ (hz i) j).2.2.2 P hp
  have hu : A.uniform (E ()) := Coordinates.uniform_unit h coupled.1
  have hit : A.probability (fun ω => E () ω ≠
      (A.integerSample (z i) 0 ω : ZMod ((P : ℕ) ^ T.n))) ≤ S.mismatch := by
    have ev : (fun ω => ∃ l, E l ω ≠ (A.integerSample (z i) 0 ω : ZMod ((P : ℕ) ^ T.n))) =
        (fun ω => E () ω ≠ (A.integerSample (z i) 0 ω : ZMod ((P : ℕ) ^ T.n))) := by
      funext ω
      exact propext ⟨fun ⟨⟨⟩, bad⟩ => bad, fun bad => ⟨(), bad⟩⟩
    rw [← ev]
    exact coupled.2
  have back := @Reindexes.residue (fromArithmetic A) h r ((P : ℕ) ^ T.n) _
    (A.integerSample (z i) 0) (E ()) S.mismatch hr base.1 hu hit
  refine ⟨E () ∘ r, back.1, ?_, ?_⟩
  · refine Experiment.union_bound h back.2 align ?_
    intro ω sampled aligned diff
    apply sampled
    rw [not_not.mp aligned]
    exact diff
  · rw [acts P hp (E ()) hu]
    exact close

end RationalAbcReading.Preliminary.Selection
