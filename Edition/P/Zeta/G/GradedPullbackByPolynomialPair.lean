/- Reading edition
Defines the pullback of a graded family along a polynomial pair. It uses coefficient
matrices of products of powers of F and G, shows the result is shift stable, and saturates
it.
-/

module
public import P.Auxiliary.F.FrobeniusTwistApproximation
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.PrimeCoordinates.P.PolynomialPairVanishingScores
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone

section Approximation3

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def powerCoeffMatrix (F G : K[X]) (δ n : ℕ) : Matrix (Fin (δ * (n - 1) + 1)) (Fin n) K :=
  fun k i => (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k

def pullbackGraded (F G : K[X]) (δ : ℕ) (a : StructuralData M) : StructuralData M := fun e =>
  ⨆ (n : ℕ) (u : K[X]) (_ : u.natDegree + (δ * (n - 1) + 1) ≤ e),
    ((a n).map (powerCoeffMatrix F G δ n)).map (multMatrix u (δ * (n - 1) + 1) e)

theorem pullbackGraded_isShiftStable (F G : K[X]) (δ : ℕ) (a : StructuralData M) : (pullbackGraded F G δ a).IsShiftStable := by
  intro α β e
  simp only [pullbackGraded, FiniteRankModel.map_iSup2]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
  have hu' : ((C α * X + C β) * u).natDegree + (δ * (n - 1) + 1) ≤ e + 1 := by
    have h1 : ((C α * X + C β) * u).natDegree ≤ (C α * X + C β).natDegree + u.natDegree :=
      natDegree_mul_le
    have h2 : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
    omega
  refine le_iSup_of_le n (le_iSup_of_le ((C α * X + C β) * u) (le_iSup_of_le hu' ?_))
  rw [SubmoduleModel.Sub.map_map2, LocalModels.shiftMatrix_eq_multMatrix, LocalModels.Truncation.mulMatrix_mul_mulMatrix _ hu]

def pullbackSaturated (F G : K[X]) (δ : ℕ) (𝔟 : SaturatedFamily M) : SaturatedFamily M := SaturatedFamily.gen _ (pullbackGraded_isShiftStable F G δ 𝔟.b)

end Approximation3

end ZetaTheory.WeightedSupport2
