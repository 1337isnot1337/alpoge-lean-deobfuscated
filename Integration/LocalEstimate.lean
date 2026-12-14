import P.M28370
import P.M84465
import P.M38660
import P.M72799
import P.M77216
import P.M83101
import P.M86419
import P.M73290
import P.M43350
import P.M13835
import P.M45432
import P.M68730
import P.M13441
import P.M16142
import P.M30284
import P.M79791
import P.M50915
import P.M76083
import P.M55470
import P.M48219
import P.M76110
import P.M75652
import P.M83716
import P.M76710

/-!
# Assemble the local estimate at the explicit auxiliary height

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M02305.
The statement in P.M67108, lines 54–61, bounds a local construction using
the explicit height F(c,n,E) from lines 6–8. The coefficients of that height
matter later because the argument for polynomial growth involves F².

This module names each input by its role in P.M57609, lines 12–129.
The constructor there first combines cell approximations with estimates
for lifted weights and words. Its upper bound uses a point in a translated
span. Its lower bound uses the size of a box outside a kernel and vanishing
of low-weight projections. Local division, congruence and the explicit
height inequalities then supply the final comparison.

The argument names below describe the imported lemmas. Their individual
proofs remain in the original project.
-/

namespace RationalAbcReading.Original

open w439130.w873140 renaming
  w779380 → LocalEstimateAt,
  w885786 → originalAuxiliaryHeight,
  w810608 → assembleLocalEstimate

-- Source references follow the argument order of the constructor.
open w439130.w873140 renaming
  w514697 → extendWithThresholds,          -- P.M86419, line 196
  w298438 → uniformLiftScale,              -- P.M75652, line 34
  w150068 → traceOfCellSets,               -- P.M55470, line 64
  w825460 → assembleApproximateLifts,      -- P.M73290, line 232
  w662427 → constructCellRepresentation,   -- P.M72799, line 384
  w227058 → monomialShiftAndUnits,         -- P.M76083, line 213
  w295783 → constructCoefficientProjections, -- P.M76710, line 335
  w923424 → liftLengthBounds,              -- P.M45432, line 6
  w843778 → scaleInequalities,             -- P.M50915, line 49
  w837317 → slabMeasureBound,              -- P.M13835, line 72
  w281775 → boxMeasureBounds,              -- P.M38660, line 242
  w006023 → liftWeightBounds,              -- P.M83101, line 74
  w951539 → liftThresholdBounds,           -- P.M16142, line 90
  w203591 → liftWordBounds,                -- P.M83716, line 31
  w250036 → coordinateKernelBound,         -- P.M28370, line 150
  w824233 → boxKernelLowerBound,           -- P.M43350, line 83
  w133101 → lowWeightProjectionVanishes,   -- P.M79791, line 311
  w221840 → pointInTranslatedSpan,         -- P.M30284, line 33
  w468892 → upperRelativeBound,            -- P.M76110, line 104
  w309904 → lowerRelativeBound,            -- P.M68730, line 32
  w965133 → localDivision,                 -- P.M48219, line 56
  w119621 → transferCongruentPoints,       -- P.M13441, line 8
  w143408 → explicitHeightBounds,          -- P.M84465, line 71
  w081014 → combineLocalBounds             -- P.M77216, line 86

-- Project 11 · P.M02305 · lines 28–31
theorem local_estimate : LocalEstimateAt originalAuxiliaryHeight :=
  @assembleLocalEstimate
    extendWithThresholds uniformLiftScale traceOfCellSets
    assembleApproximateLifts constructCellRepresentation
    monomialShiftAndUnits constructCoefficientProjections liftLengthBounds
    scaleInequalities slabMeasureBound boxMeasureBounds
    liftWeightBounds liftThresholdBounds liftWordBounds
    coordinateKernelBound boxKernelLowerBound lowWeightProjectionVanishes
    pointInTranslatedSpan upperRelativeBound lowerRelativeBound
    localDivision transferCongruentPoints
    explicitHeightBounds combineLocalBounds

end RationalAbcReading.Original
