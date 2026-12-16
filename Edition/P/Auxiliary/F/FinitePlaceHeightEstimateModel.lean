/- Reading edition
Assembles finite place pairing limits, degree estimates and uniform bounds into a height
estimate model for sequences of ordered coprime positive summands and their sums.
-/

module

public import P.Auxiliary.T.TripleNormFiniteFieldComparison
public import P.Auxiliary.G.GenericFinitePlacesForCountableWidths
public import P.Auxiliary.L.LocalPointLiftsAndAdjustedHeightBounds
public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnesses
public import P.Auxiliary.F.FiniteFieldSchemeShearEstimates
public import P.PrimeCoordinates.U.UniformArithmeticTowerApproximation
public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution
public import P.Auxiliary.F.ForwardStepForAllDepths
public import P.Auxiliary.L.LinearCombinationScaleAndModuliBounds
public import P.Auxiliary.H.HeightModelAndLocalPointAxioms
public import P.Auxiliary.S.SignTensorApproximationHardness
public import P.AdditionalResults.S.SixModulePublicInterface

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

def AdmissibleModelData.toHeightEstimateModel2 {R : GrowthScale} (S : AdmissibleModelData R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.ExpBounded (asIntegerSequence c)) :
    HeightEstimateModel R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toHeightModel := S.heightModel
    busemannSlope_lower_bound := S.busemannSlope_lower_bound hn
    good := S.curve_point_gives_solution hn
    bound3 := S.hSignSq
    S := S.tripleNormLimit
    S_sub_le_dist_sum := S.tripleNormLimit_sub_le
    normalizedPairLimit := S.normalizedPairLimit
    logRatioPairing := S.logRatioPairing a c
    finitePair_mul_pow_eq := S.finitePair_mul_pow_eq
    finitePair_eq_zero_of_depth_zero := S.finitePair_eq_zero_of_depth_zero
    logRatioPairing_eq_depth_mul_busemannSlope := S.logRatioPairing_eq_depth_mul_busemannSlope hac hc
    finitePair_sub_le := S.finitePair_sub_le
    UniformBounds2 := S.span_le2 h hc
    κ₁ := S.κ₁
    kappa_triple_norm_bound := S.kappa_triple_norm_bound hn }

end AuxiliaryTheory.GrowthScaleModels
