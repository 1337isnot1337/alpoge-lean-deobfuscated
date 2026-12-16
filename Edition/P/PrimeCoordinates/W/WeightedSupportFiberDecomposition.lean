/- Reading edition
For unit-mass triple extension L and cancelsOnTriple y, SL2GradedModel limits and
dimension maps split supportFiberLimit (w•L ⊞₂ y) via limitDensity and limitSlopeMap.
-/

module

public import P.PrimeCoordinates.O.OppositeFamilyDimensionMapExistence
public import P.PrimeCoordinates.B.BinomialStepFiltrationBounds
public import P.PrimeCoordinates.I.IntegerGradingFromComplementaryFlags
public import P.PrimeCoordinates.S.SupportFiberLimitWeightedShift
import P.PrimeCoordinates.S.SL2ModelsApproximatingFibreLaws
import P.PrimeCoordinates.E.ExactAndApproximateFibreLaws

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem IsProjectiveTripleExtension.exists_sl2_model_approx {L : OnePoint K → UnitFiltration M} (hL : IsProjectiveTripleExtension p L) (ha : hasAtomlessProjectiveLaws p L) (j : ℕ) :
    ∃ S : SL2GradedModel M, (∀ y, cancelsOnTriple L y → ∀ a, S.IsStableUnderGradedShifts (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration (embed2 p s)) (L (embed2 p s)) ≤ 3 / 2 * √M.mass2 / p ^ j :=
  FibreLawApproximation.exists_sl2_model_approx p hL ha j

private theorem structured_family_fiber_compatibility (S : SL2GradedModel M) : FibreLawApproximation.FibreLaws p S.pointFiltration {y | ∀ a, S.IsStableUnderGradedShifts (y.step a)} :=
  ⟨S.supportFiberLimit_add_weighted p, fun _ hy _ _ ne => have ne' := (embed2 p).injective.ne ne
    (S.opposite_of_distinct_points ne').cancelsOnSteps_iff_innerCancels.1 fun a => S.cell_split_of_invariant (hy a) ne'⟩

private theorem fiber_compatibility_of_approximation {L : OnePoint K → UnitFiltration M} (hL : IsProjectiveTripleExtension p L) (ha : hasAtomlessProjectiveLaws p L) :
    FibreLawApproximation.FibreLaws p L {y | cancelsOnTriple L y} := by
  refine .of_approx_forall_pos fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.mass2)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, hSub, controlled_approx_of_same_point⟩ := hL.exists_sl2_model_approx p ha j
  exact (((structured_family_fiber_compatibility p S).mono hSub).scale_inv_pow j).approx fun s => (controlled_approx_of_same_point s).trans hj

private theorem fiber_compatibility_of_unit_mass (hM : M.mass2 = 1) {L : OnePoint K → UnitFiltration M} (hL : IsProjectiveTripleExtension p L) :
    FibreLawApproximation.FibreLaws p L {y | cancelsOnTriple L y} := by
  refine .of_approx_forall_pos fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, controlled_approx_of_same_point, hSpec⟩ := hL.exists_atomless_approx_extension_of_unit_mass p hM hε
  have hImageLaws : FibreLawApproximation.FibreLaws p L' (FiniteRankModel.mapFiltration φ hφ '' {y | cancelsOnTriple L y}) :=
    (fiber_compatibility_of_approximation p hL' ha).mono (Set.forall_mem_image.2 hSpec)
  exact (hImageLaws.approx (L := fun v => FiniteRankModel.mapFiltration φ hφ (L v)) controlled_approx_of_same_point).of_map_hom

theorem support_fiber_limit_weighted_add (hM : M.mass2 = 1) {L : OnePoint K → UnitFiltration M} (hL : IsProjectiveTripleExtension p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → UnitFiltration M) (hy : ∀ v ∈ C, cancelsOnTriple L (y (embed2 p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (embed2 p v) = ω v) (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) (fun v => w v • L v ⊞₂ y v) (embed2 p s) =
      limitDensity C ω • L (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s) :=
  (fiber_compatibility_of_unit_mass p hM hL).fibre C y hy ω w hw s
end AuxiliaryTheory.PrimeCoordinates
