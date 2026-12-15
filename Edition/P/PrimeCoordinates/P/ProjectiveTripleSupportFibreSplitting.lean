/- Reading edition
Approximates projective triple extensions with atomless laws and splits support fibre
limits into a weighted projective contribution and a cancelling remainder.
-/

module

public import P.PrimeCoordinates.P.ProjectiveTripleDimensionExtension
public import P.PrimeCoordinates.B.BinomialSubstitutionStepShifts
public import P.PrimeCoordinates.I.IntegerGradingFromComplementaryTails
public import P.PrimeCoordinates.P.PointFiltrationSupportLimitSplit
import P.PrimeCoordinates.S.SL2ModelsApproximatingFibreLawsPart2
import P.PrimeCoordinates.E.ExactAndApproximateFibreLawsPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem IsProjectiveTripleExtension.exists_sl_two_representation {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (ha : hasAtomlessProjectiveLaws p L)
    (j : ℕ) : ∃ S : SL2GradedModel M, (∀ y, cancelsOnTriple L y → ∀ a, S.BoundedTensorSublattice (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration (embed2 p s)) (L (embed2 p s)) ≤ 3 / 2 * √M.mass2 / p ^ j :=
  FibreSystem.exists_sl_two_representation p hL ha j

private theorem fiber_compatibility_of_approximation {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (ha : hasAtomlessProjectiveLaws p L) :
    FibreSystem.FibreLaws p L {y | cancelsOnTriple L y} := by
  refine FibreSystem.FibreLaws.of_approx_forall_pos fun ε hε => ?_
  have lim : Tendsto (fun j : ℕ => (3 / 2 * √M.mass2 / p ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  obtain ⟨j, hj⟩ := (lim.eventually (eventually_le_nhds hε)).exists
  obtain ⟨S, hSSpec, controlled_approx_of_same_point⟩ := IsProjectiveTripleExtension.exists_sl_two_representation p hL ha j
  have pointFiltration : FibreSystem.FibreLaws p S.pointFiltration {y | cancelsOnTriple L y} := ⟨fun C y hy ω w hw s =>
    S.supportFiberLimit_add_weighted p C y (fun v hv => hSSpec _ (hy v hv)) ω w hw s, fun y hy _ _ ne =>
    have h := (embed2 p).injective.ne ne
    (S.opposite_of_distinct_points h).compatible_iff_params_ok.1 fun a => S.cell_split_of_invariant (hSSpec y hy a) h⟩
  exact (pointFiltration.smul_inv_prime_pow j).approx fun s => (controlled_approx_of_same_point s).trans hj

theorem support_fiber_limit_weighted_add (hM : M.mass2 = 1) {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L)
    (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → TriBits M) (hy : ∀ v ∈ C, cancelsOnTriple L (y (embed2 p v)))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (embed2 p v) = ω v)
    (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) (fun v => w v • L v ⊞₂ y v) (embed2 p s) =
      limitDensity C ω • L (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s) := by
  refine (FibreSystem.FibreLaws.of_approx_forall_pos (Y := {y | cancelsOnTriple L y}) fun ε hε => ?_).fibre C y hy ω w hw s
  obtain ⟨M', φ, hφ, L', hL', ha', controlled_approx_of_same_point, hLiftSpec⟩ := IsProjectiveTripleExtension.exists_dimension_map_of_unit_mass p hM hL hε
  refine FibreSystem.PathApproximation.map_hom (φ := φ) (hφ := hφ) <|
    ((fiber_compatibility_of_approximation p hL' ha').mono ?_).approx controlled_approx_of_same_point
  rintro _ ⟨y, hy, rfl⟩; exact hLiftSpec y hy

end AuxiliaryTheory.PrimeCoordinates
