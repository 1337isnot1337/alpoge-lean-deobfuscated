/- Reading edition
Combines auxiliary height, determinant, and successive minima estimates to obtain subspace
gap bounds and derives the integer version through rational reduction. The theorem
`kappaBound_holds` concludes the subspace gap statement, not a kappa bound.
-/

import P.ExplicitBounds.S.SubspaceTheoremReductionStatements
section

namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
def assembledSubspaceThreshold (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  exceptionalSubspaceThreshold (importedKappa37 growthFn C₃ degreeBound) C₃ C₇ Cₛ exponentFn

def totalBound2 (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn shiftFn : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  rationalSubspaceConstant (assembledSubspaceThreshold growthFn C₃ degreeBound C₇ Cₛ exponentFn) shiftFn

theorem kappaBound_holds {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}
    (hH : OrthogonalHeightBoundWith growthFn) (hGapBoundFromIngredients : GapBoundFromIngredients) (hSubspaceTheoremFromIngredients : SubspaceTheoremFromIngredients) (h₁ :
        SuccessiveMinimaExist2) (h₃ : SecondMinkowskiBound C₃)
    (h₄ : AlmostOrthogonalBasisExists degreeBound) (hCB : CompoundMatrixFunctorial) (hArchimedeanDetBound : ArchimedeanDetBound) (hUltrametricDetBound :
        UltrametricDetBound)
    (hWedgeOrthogonalComplementBasis : WedgeOrthogonalComplementBasis) (h₇ : LargeGapForcesRigidWedge C₇) (hRigidSubspaceHeightBound : RigidSubspaceHeightBound2) (hN :
        OrthogonalVectorSmallHeight) (hS : IntegralRowScalingExists Cₛ)
    (hP : IntegralRescalingWithNormBounds exponentFn) : SubspaceGapWith (assembledSubspaceThreshold growthFn
        C₃ degreeBound C₇ Cₛ exponentFn) :=
  hSubspaceTheoremFromIngredients _ C₃ C₇ Cₛ exponentFn h₁ h₃ h₇ hRigidSubspaceHeightBound hN hS hP (hGapBoundFromIngredients growthFn C₃ degreeBound hH h₃ h₄ hCB
      hArchimedeanDetBound hUltrametricDetBound hWedgeOrthogonalComplementBasis)

theorem totalBound_holds {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn shiftFn : ℕ → ℕ}
    (hH : OrthogonalHeightBoundWith growthFn) (hGapBoundFromIngredients : GapBoundFromIngredients) (hSubspaceTheoremFromIngredients : SubspaceTheoremFromIngredients) (h₁ :
        SuccessiveMinimaExist2) (h₃ : SecondMinkowskiBound C₃)
    (h₄ : AlmostOrthogonalBasisExists degreeBound) (hCB : CompoundMatrixFunctorial) (hArchimedeanDetBound : ArchimedeanDetBound) (hUltrametricDetBound :
        UltrametricDetBound)
    (hWedgeOrthogonalComplementBasis : WedgeOrthogonalComplementBasis) (h₇ : LargeGapForcesRigidWedge C₇) (hRigidSubspaceHeightBound : RigidSubspaceHeightBound2) (hN :
        OrthogonalVectorSmallHeight) (hS : IntegralRowScalingExists Cₛ)
    (hP : IntegralRescalingWithNormBounds exponentFn) (hQ : RationalReductionFromIngredients) (hG : GaloisClosureDiscBound shiftFn) (hB :
        HeightInvariantUnderEmbedding)
    (hGH : HeightInvariantUnderAutomorphism) (hT : IntegerRelationFromFieldRelation) : IntegerSubspaceGapWith
        (totalBound2 growthFn C₃ degreeBound C₇ Cₛ exponentFn
        shiftFn) :=
  hQ _ shiftFn (kappaBound_holds hH hGapBoundFromIngredients hSubspaceTheoremFromIngredients h₁ h₃ h₄ hCB hArchimedeanDetBound hUltrametricDetBound hWedgeOrthogonalComplementBasis h₇ hRigidSubspaceHeightBound hN hS hP) hG hB hGH hT

end ArithBounds.SubspaceTheorem2
