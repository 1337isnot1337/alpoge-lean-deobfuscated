import P.M13026
import P.M20280
import P.M31342
import P.M37136
import P.M79590
import P.M78287
import P.M55705
import P.M90617
import P.M85644
import P.M39999
import P.M44334
import P.M36572
import P.M71548
import P.M17311
import P.M86852
import P.M30838
import P.M55106
import P.M81542
import P.M21694
import P.M26972
import P.M62557
import P.M36259
import P.M93701
import P.M58460
import P.M78561
import P.M04806
import P.M63074

/-!
# Grid extension and elimination of higher Witt coordinates

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M85002.
Both conclusions use the reduction to level zero in P.M00775, lines 58–62.
A determinant estimate controls powers of a derivative ideal. Removing
the higher Witt coordinates then leaves polynomials supported on the
zeroth coordinates.

The first branch proves a one-slot vanishing criterion and extends it
to all dimensions. Vanishing on a bounded integer grid then propagates
to every integer point with a loss in the weight threshold.

The second branch produces a nonzero homogeneous polynomial of bounded
degree whose Frobenius lift lies in the derivative ideal. It first works
over an algebraically closed field and then descends the conclusion.
The two target predicates are in P.M18430, lines 25–39.
-/

noncomputable section
namespace RationalAbcReading.Original.Elimination

open w439130.w846084 renaming
  w158538 → GridExtension,
  w892680 → gridBound,
  w711835 → EliminationStatement,
  w278427 → assembleGridAndElimination

-- The order follows the 27 hypotheses of P.M00775, lines 96–101.
open w439130.w846084 renaming
  w992386 → polynomialDependence,                -- P.M13026, line 7
  w464224 → reduceSubspacePreservingImage,       -- P.M20280, line 288
  w877589 → uniqueBoxRemainder,                  -- P.M31342, line 216
  w934703 → weightedRemainderBound,              -- P.M37136, line 125
  w053693 → divisorPreservesSupport,             -- P.M85644, line 7
  w760574 → eliminateOneVariableFromPair,        -- P.M39999, line 54
  w604025 → constructLeadingCoefficientRelation, -- P.M79590, line 351
  w657301 → determinantIdealPowerBound,          -- P.M78287, line 185
  w358047 → reduceIdealPowers,                   -- P.M55705, line 58
  w550129 → descendFromIdealPower,               -- P.M90617, line 141
  w150834 → derivativePreservesClosedSupport,    -- P.M44334, line 26
  w417270 → translationOnComplement,             -- P.M36572, line 70
  w712777 → powerBoundForClosedSupport,          -- P.M71548, line 40
  w547751 → idealPowerDerivativeBound,           -- P.M17311, line 28
  w105064 → productWeightExtremes,               -- P.M86852, line 58
  w770320 → extractIrreducibleFactor,            -- P.M30838, line 24
  w336557 → nonzeroLevelZeroDerivative,          -- P.M55106, line 22
  w101763 → removeHigherCoordinate,              -- P.M81542, line 37
  w820782 → reduceToLevelZero,                   -- P.M21694, line 88
  w510258 → homogeneousLiftFromLevelZero,        -- P.M26972, line 151
  w200089 → oneSlotGridVanishing,                -- P.M62557, line 34
  w640534 → sliceCommutesWithTranslation,        -- P.M36259, line 118
  w518375 → oneSlotZeroCriterion,                -- P.M93701, line 46
  w614769 → extendZeroCriterionToAllDimensions,  -- P.M58460, line 43
  w932055 → gridExtensionFromZeroCriterion,      -- P.M78561, line 9
  w025775 → eliminationOverAlgebraicClosure,     -- P.M04806, line 26
  w966926 → descendEliminationToBaseField        -- P.M63074, line 99

-- Project 11 · P.M85002 · lines 32–36
theorem grid_extension_and_elimination : GridExtension gridBound ∧ EliminationStatement :=
  assembleGridAndElimination
    polynomialDependence reduceSubspacePreservingImage
    uniqueBoxRemainder weightedRemainderBound
    divisorPreservesSupport eliminateOneVariableFromPair
    constructLeadingCoefficientRelation determinantIdealPowerBound
    reduceIdealPowers descendFromIdealPower
    derivativePreservesClosedSupport translationOnComplement
    powerBoundForClosedSupport idealPowerDerivativeBound
    productWeightExtremes extractIrreducibleFactor
    nonzeroLevelZeroDerivative
    removeHigherCoordinate reduceToLevelZero
    homogeneousLiftFromLevelZero oneSlotGridVanishing
    sliceCommutesWithTranslation oneSlotZeroCriterion
    extendZeroCriterionToAllDimensions gridExtensionFromZeroCriterion
    eliminationOverAlgebraicClosure descendEliminationToBaseField

-- Project 11 · P.M85002 · lines 38–40
theorem extend_from_bounded_grid : GridExtension gridBound := grid_extension_and_elimination.1

theorem eliminate : EliminationStatement := grid_extension_and_elimination.2

end RationalAbcReading.Original.Elimination
