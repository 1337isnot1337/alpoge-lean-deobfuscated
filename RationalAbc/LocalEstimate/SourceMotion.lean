import RationalAbc.LocalEstimate.NodeMotion
import RationalAbc.LocalEstimate.SlotLift
import RationalAbc.LocalEstimate.ResidueDifference

/-!
# One action for the source and every interpolation node

Project 11, P.M14673:78–99 and P.M40186:68–98, specialized to one slot
of length one. The archive moves all global objects and commutes with
reduction at every prime. We only need compatibility at the selected
primes, and degree preservation on regular objects.

Use the same action twice. First move the lift onto one box coordinate.
Next move that source to each sheared tuple. The second move works for all
nodes outside one exceptional set, without summing their error budgets.
The existence of the action and the entropy calibration remain inputs.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.Preliminary.Selection
open ResidueSampling IntegerFrame LocalGeometry LocalGeometry.LinearSystems
open LocalGeometry.LinearSystems.LatticeFiltration LocalGeometry.PrimeGeometry.Estimates
open LocalGeometry.PrimeCosts.Congruence
open LocalEstimate UniformTransfer WeightedCount.Support

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

variable {A : PrimeArithmetic} {L : Levels.Geometry A.arithmetic} {n : ℕ}

/-- At each prime the inverse symmetry acts on steps by an order
isomorphism preserving the valuation. It recovers the original reduction. -/
def CompatibleMotion (S : SizeWitness A.arithmetic n) (model : Levels.LocalModel L)
    (move : A.Global → Equiv.Perm A.arithmetic.Ω → A.Global) : Prop :=
  (∀ y, A.regular y → ∀ r : Equiv.Perm A.arithmetic.Ω, Reindexes A.experiment_eq r →
    Reindexes A.experiment_eq ⇑r.symm → A.degree (move y r) = A.degree y) ∧
  ∀ y, ∀ r : Equiv.Perm A.arithmetic.Ω,
    Reindexes A.experiment_eq r → Reindexes A.experiment_eq r.symm →
    ∀ P ∈ S.primes, ∃ (g : (model.fibre P).Symmetry)
      (f : (A.W P).M.Sub Unit ≃o (A.W P).M.Sub Unit),
      (model.fibre P).reindex g = ⇑r.symm ∧
      (∀ V, val (f V) = val V) ∧
      (∀ (X : (A.W P).M.UnitFiltration) c,
        ((model.fibre P).act g X : (A.W P).M.UnitFiltration).step c = f (X.step c)) ∧
      (model.fibre P).act g (A.reduce P (move y r)) = A.reduce P y

-- A scalar uniform map gives a uniform singleton tuple after reindexing.
private theorem uniform_moved_unit {X : Experiment} {h : X = Coordinates.experiment}
    {r : X.Ω → X.Ω} (hr : Reindexes h r) {Γ : Type} [Fintype Γ]
    {E : X.Ω → Γ} (hu : X.uniform E) : X.uniform (fun ω (_ : Unit) => E (r ω)) := by
  subst X
  obtain ⟨g, I, hg, hr⟩ := hr
  change r = ⇑g at hr
  subst r
  change Coordinates.Uniform E at hu
  have moved := hu.rename hg
  refine ⟨Coordinates.IsLocal.comp moved.1 (fun c (_ : Unit) => c), fun c => ?_⟩
  have eq : (fun ω => (fun _ : Unit => E (g ω)) = c) = (fun ω => E (g ω) = c ()) := by
    funext ω
    exact propext ⟨fun he => congrFun he (), fun he => funext fun | () => he⟩
  simpa only [eq, Fintype.card_fun, Fintype.card_unit, pow_one, Function.comp_apply] using
    moved.2 (c ())

variable {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {b C Q k : ℕ}
  {l : T.ι} {s : WittCoordIdx T.dep → ℝ≥0}

/-- Produce the source degree estimates and the node comparisons used
together in Path.of_jets. The action on the chosen source fixes the particular
reductions for which the later integral realizations must be supplied. -/
theorem slot_source_and_nodes (pre : Preconditions S b C J t Q)
    (model : Levels.LocalModel L) (move : A.Global → Equiv.Perm A.arithmetic.Ω → A.Global)
    (motion : CompatibleMotion S model move)
    (read : ∀ P ∈ S.primes, ∀ F E : A.arithmetic.Ω → ZMod ((P : ℕ) ^ T.n),
      A.arithmetic.uniform F → A.arithmetic.uniform E →
      (model.fibre P).entropy (fun ω => F ω - E ω) =
        finiteEntropy (fromArithmetic A.arithmetic) (fun ω => F ω - E ω))
    (Z : Label T.dep → A.arithmetic.Ω → ℤ) (z : Label T.dep → ℝ)
    (box : BoxTuple A.experiment_eq Z z) (hz : ∀ i, z i ∈ S.sizes)
    (hl : T.dep l = 1) (digit : WittCoordIdx T.dep) (slot : slotOf digit = l)
    (indicator : ∀ β, s β = if slotOf β = l then 1 else 0)
    (N : Fin k → ℤ) (bound : ∀ v, |N v| ≤ k) :
    ∃ source, A.degree source ≤ weightedReference S z (weights T.dep s 0) +
        (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J ∧
      A.degree source ≤ J ^ (5 / 4 : ℝ) ∧
      ∃ r : Fin k → Equiv.Perm A.arithmetic.Ω,
        (∀ v, Reindexes A.experiment_eq (r v) ∧ Reindexes A.experiment_eq (r v).symm) ∧
        S.exceptAtMost (J ^ 6) fun P => ∀ v E,
          A.arithmetic.coupled ((P : ℕ) ^ T.n)
            (undo Z (digit, false) (digit, true) (-N v)) E
            (100 * tolerance J - 2 * k * Real.exp (z (digit, true) - z (digit, false))) →
          A.arithmetic.distance P (A.reduce P (move source (r v)))
            (S.ζ P E (weights T.dep s 0)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
  have entropy := differenceEntropy_of_finite (S := S) A.experiment_eq model read
  have transfer := source_from_slot pre A.experiment_eq model entropy Z z box hz hl digit slot indicator
  obtain ⟨source, upper, cap, close⟩ := transfer (by
    intro r hr hi
    let j : Fin T.n := ⟨0, pre.positive⟩
    let y := S.lift (z (digit, false)) j
    have regular : A.regular y := (S.lift_spec _ (hz (digit, false)) j).1
    refine ⟨move y r, motion.1 y regular r hr hi, ?_⟩
    intro P hp E hu
    have uniform := uniform_moved_unit (E := E) hr hu
    have equal := test_distance_of_motion (A := A) (S := S) (y := y)
      (a := Pi.single ((), j) 1) model (move y) (motion.2 y) r hr hi P hp
      (fun _ : Unit => E ∘ r) uniform
    have cancel : (E ∘ r) ∘ r.symm = E := by funext ω; simp
    rw [cancel] at equal
    exact equal)
  exact ⟨source, upper, cap, BoxTuple.node_comparison_of_motion (A := A)
    (α := (digit, false)) (γ := (digit, true)) box (by simp) close model
      (move source) (motion.2 source) N bound⟩

end RationalAbcReading.Preliminary.Selection
