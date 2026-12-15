/- Reading edition
Packages the main integral bound and degree one statements as consequences of their
component hypotheses and reformulates the integral bound as a uniform existence statement
over finite index types.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open ArithmeticCore.UniformSelection.SplitGadget

theorem integral_bound_of_components (hBase34 : IntegerStageFromLemmas) (hRationalAux : WittFamilyDegreeEstimate) (wittInput : FrobeniusLiftProperties)
    (heightWindow2 : PowerShiftStatement) (detPointBound2 : HeightEvalBound) (smallDetLattice : SmallDeterminantLatticeExists) : integerVanishingFromWittInputs :=
  hBase34 hRationalAux wittInput heightWindow2 detPointBound2 smallDetLattice

theorem degree_one_of_components (hBase34 : GadgetStageFromLemmas) (reductionAssembly : GadgetReductionAssembly) (homogenization : HomogenizationProperties) (renameMonomial : PolynomialBoundRenameMonomial)
    (denomBound2 : CommonDenominatorBound) (levelEstimates2 : ScaledLevelEstimates) (valuationScaling : PrimeValuationSumScaling) (detPointBound2 : HeightEvalBound) (gadgetExists : GadgetPolynomialExists) : rationalBoundFromIntegerVanishing :=
  hBase34 reductionAssembly homogenization renameMonomial denomBound2 levelEstimates2 valuationScaling detPointBound2 gadgetExists

theorem integralBound_iff_uniform : HasSmallRelation3 ↔ ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k → ∃ κ, ∀ m, ∃ J₀ Q : ℕ, HasSmallVanishingForm α β σ φ n k κ m J₀ Q := Iff.rfl

end ArithmeticCore.UniformSelection.HasSmallRelation3
