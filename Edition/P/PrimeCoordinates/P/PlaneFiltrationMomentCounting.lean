/- Reading edition
Computes first moments of plane and line filtrations and bounds the sum of squared line
norms using the plane norm and point norms.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveModelIntegralBound
public import P.PrimeCoordinates.P.PlaneCurveDimensionGrowthBounds
public import P.Auxiliary.P.ProjectiveFiltrationGradedJets
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimit
import P.PrimeCoordinates.P.ProjectiveLineFirstMoments
import P.PrimeCoordinates.P.PlaneInequalityByFrobeniusApproximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem ProjectivePlaneFiltrationData.plane_first_moment_eq_sum (P : ProjectivePlaneFiltrationData p M) : P.signedCoordinateSum.mean2 = P.c.z.mean2 + ∑ j, ∑ a, (P.z j a).mean2 :=
  BinaryProjectiveTriple.plane_first_moment_eq_sum P P.integerStep_H
theorem ProjectivePlaneFiltrationData.sum_line_first_moments (P : ProjectivePlaneFiltrationData p M) : ∑ j, (P.parallelLineFiber j).mean2 + ∑ a, ∑ b, (P.incidentLineFiber a b).mean2 =
    (p + 1) * (P.c.z.mean2 + ∑ j, ∑ a, (P.z j a).mean2) := BinaryProjectiveTriple.sum_line_first_moments P
theorem ProjectivePlaneFiltrationData.count2 (P : ProjectivePlaneFiltrationData p M) : ∑ j, norm2 (P.parallelLineFiber j) ^ 2 + ∑ a, ∑ b, norm2 (P.incidentLineFiber a b) ^ 2 -
    p * (norm2 P.c.z ^ 2 + ∑ j, ∑ a, norm2 (P.z j a) ^ 2) ≤ norm2 P.signedCoordinateSum ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.model_integral_pos.and P.model_integral_le_pow).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.plane_first_moment_eq_sum
  have hP := P.sum_line_first_moments
  simp only [linearMomentDeficit, quadraticMomentDeficit, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.incidentLineFiber a b).mean2 =
      (p + 1) * (P.c.z.mean2 + ∑ j, ∑ a, (P.z j a).mean2) - ∑ j, (P.parallelLineFiber j).mean2 := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem importedPlaneHeightTheorem (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z
    let scaledZ : M.F := ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z'
    ∑ j, norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily z₀ z j)) ^ 2 + ∑ a, ∑ b, norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (incidentLineFamily z a b)) ^ 2 -
        p * (norm2 z₀ ^ 2 + ∑ j, ∑ a, norm2 (z j a) ^ 2) ≤
      norm2 (supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun j => (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily z₀ z j)).gradedJetSpace f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • scaledZ) ^ 2 := BinaryProjectiveTriple.lhs_le_rhs_of_integer_bound ProjectivePlaneFiltrationData.count2 ProjectivePlaneFiltrationData.integerStep_H f c z s
end AuxiliaryTheory.PrimeCoordinates
