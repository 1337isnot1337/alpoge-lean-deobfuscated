import RationalAbc.FirstPrime
import RationalAbc.LocalEstimate.BoxNodeShift

/-!
# Size and distribution of a moved endpoint tuple

Project 11, P.M97351:25–56, P.M40186:85–97. The exact box law
survives a common coordinate permutation, without a new coupling
error. The true label has size t², while every false label lies
above the starting size J/Q¹² + 2t². Both sizes belong to the
witness's finite list, even at the last allowable grid index.
-/

noncomputable section
open scoped NNReal Real
open MeasureTheory
namespace RationalAbcReading.Preliminary.Selection
open ResidueSampling LocalEstimate UniformTransfer WeightedCount.Support

/-- Reindexing all rows together preserves their joint law. -/
theorem BoxTuple.reindex {X : Experiment} {h : X = Coordinates.experiment}
    {σ : Type} [Fintype σ] {Z : σ → X.Ω → ℤ} {z : σ → ℝ} {r : X.Ω → X.Ω}
    (box : BoxTuple h Z z) (hr : Reindexes h r) :
    BoxTuple h (fun i => Z i ∘ r) z := by
  subst X
  obtain ⟨g, I, hg, hr⟩ := hr
  change r = ⇑g at hr
  subst r
  have loc : ∀ i, Coordinates.IsLocal (Z i) := box.1
  have first := Coordinates.IsLocal.tuple loc
  have moved : ∀ i, Coordinates.IsLocal (Z i ∘ g) := fun i => (loc i).rename hg
  have law : Coordinates.tupleLaw (fun i => Z i ∘ g) = Coordinates.tupleLaw Z := by
    ext U hU
    rw [Coordinates.tupleLaw, Coordinates.tupleLaw,
      Measure.map_apply (Coordinates.IsLocal.tuple moved).measurable hU,
      Measure.map_apply first.measurable hU]
    have eq := Coordinates.probability_rename (first.comp (fun w => w ∈ U)) hg
    have value := congrArg ENNReal.ofReal eq
    simp only [Coordinates.probability] at value
    rw [ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _)] at value
    exact value
  change Coordinates.NearBox (fun i => Z i ∘ g) z 0
  refine ⟨moved, ?_⟩
  rw [law]
  exact box.2

variable {A : ArithmeticData} {T : RuleSystem} {S : SizeWitness A T.n}
  {J t : ℝ} {b C Q : ℕ}

/-- The grid index is strictly below Q¹³ + 1. Its successor therefore
still fits into the range of Q¹³ + 2 values in requiredSizes. -/
theorem gridSize_mem (pre : Preconditions S b C J t Q) (x : GridIndex T Q) :
    gridSize J t Q x ∈ S.sizes := by
  classical
  rw [pre.sizes, requiredSizes]
  rcases x with ⟨β, i⟩ | ⟨β, b⟩
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i.val + 1, Finset.mem_range.mpr (Nat.succ_lt_succ i.isLt), rfl⟩
  cases b
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [gridSize]⟩
  exact Finset.mem_insert_self _ _

theorem endpoint_gap (pre : Preconditions S b C J t Q) (digit : WittCoordIdx T.dep) :
    gridSize J t Q (endpoint T Q (digit, true)) -
      gridSize J t Q (endpoint T Q (digit, false)) ≤ -t ^ 2 := by
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have base : 2 * t ^ 2 ≤ firstSize J t Q := by unfold firstSize; exact le_add_of_nonneg_left (by positivity)
  simp only [endpoint, gridSize]
  apply sub_le_iff_le_add.mpr
  rw [← sub_le_iff_le_add']
  exact (show t ^ 2 - -(t ^ 2) ≤ firstSize J t Q by linarith).trans
    (le_add_of_nonneg_right (by positivity))

end RationalAbcReading.Preliminary.Selection
