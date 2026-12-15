import RationalAbc.LocalEstimate.SpectralLaws

/-!
# Cell projectors as products of one-coordinate spectral cuts

Archive P.M50209. Each chosen projector and the spectral evaluation
of its indicator have the same range and complementary range, so
they are equal. On the first Gaussian coordinate in a pair, the
indicator of bin i gives the spectral projector for floor value i.

The identification of an opposite pair used here assumes both
ray identities, one for each half of the pair.
The last proof takes the intersection of the bins in a fixed order.
The list calculation and commutation test are in GridInputs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}

namespace GaussianModel
variable (X : GaussianModel p Ω j κ) {E : Set (PairSample B)}

theorem cell_idempotent (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.cell_action.2.1 E E hE hE, Set.inter_self]

theorem operatorImage_cell (hE : MeasurableSet E) : operatorImage (X.e E) = X.C.cell E := X.cell_action.2.2.2.1 E hE

theorem operatorImage_one_sub_cell (hE : MeasurableSet E) : operatorImage (1 - X.e E) = X.C.cell Eᶜ := by
  rw [← X.cell_action.1, ← Set.union_compl_self E, X.cell_action.2.2.1 E _ hE hE.compl disjoint_compl_right,
    add_sub_cancel_left, X.operatorImage_cell hE.compl]

theorem cell_eq_indicator_eval (hE : MeasurableSet E) : X.e E = cellEval X.C (E.indicator 1) := by
  have image : ∀ F : Set (PairSample B), MeasurableSet F → operatorImage (cellEval X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [operatorImage_cellEval (.indicator_one hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl : 1 - cellEval X.C (E.indicator 1) = cellEval X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← cellEval_add (.indicator_one hE.compl) (.indicator_one hE), Set.indicator_compl_add_self, cellEval_one]
  refine SubmoduleModel.projector_eq_of_ranges_eq (X.cell_idempotent hE) ?_ ((X.operatorImage_cell hE).trans (image E hE).symm) ?_
  · rw [← cellEval_mul (.indicator_one hE) (.indicator_one hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.operatorImage_one_sub_cell hE).trans (image _ hE.compl).symm

theorem squareIntegrable_first (β : B) : SquareIntegrableCoordinate X.C fun ω => (ω β).1 where
  measurable := by fun_prop
  mem := by
    rw [X.law, gaussianPairs]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))


-- The individual factor in archive P.M50209:67–69, useful on its own.
theorem floorProjector_first {n : OppositePair Ω} (β : B)
    (up : ∀ a, X.C.cell {ω | a ≤ (ω β).1} = n.up.step a)
    (down : ∀ a, X.C.cell {ω | a ≤ -(ω β).1} = n.down.step a) (D : ℕ) (i : ℤ) :
    n.floorProjector p D i = X.e {ω | floorIndex p D (ω β).1 = i} := by
  have line : MeasurableSet {a | floorIndex p D a = i} :=
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have h : MeasurableSet {ω : PairSample B | floorIndex p D (ω β).1 = i} := (X.squareIntegrable_first β).measurable line
  rw [← coordinatePair_eq (X.squareIntegrable_first β) up down, OppositePair.floorProjector,
    spectralEval_coordinatePair _ (.indicator_one line), X.cell_eq_indicator_eval h]
  rfl

theorem floorCell_eq_orderedProduct {N : B → OppositePair Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (down : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).down.step a) (D : ℕ) (k : B → ℤ) :
    X.e (floorCell (p := p) D k) = orderedProduct fun β => (N β).floorProjector p D (k β) := by
  have line : ∀ i, MeasurableSet {a | floorIndex p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have measurable : ∀ β, MeasurableSet {ω : PairSample B | floorIndex p D (ω β).1 = k β} := fun β => (X.squareIntegrable_first β).measurable (line _)
  have one : ∀ β, (N β).floorProjector p D (k β) = X.e {ω | floorIndex p D (ω β).1 = k β} := fun β =>
    X.floorProjector_first β (up β) (down β) D (k β)
  simp only [one]
  rw [orderedProduct, ← X.cell_projector_list measurable]
  exact congrArg _ (Set.ext fun ω => by simp [floorCell, floorIndex])
end GaussianModel

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
