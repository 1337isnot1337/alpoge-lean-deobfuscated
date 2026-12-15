/- Reading edition
Packages chains of intermediate hypotheses into reduction statements for torsion
generation, rational torsion bounds and graded families, then combines all of them to
derive the uniform domain constant bound.
-/

import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements
import P.PureShimura.I.IntegralityLocalizationInputs
import P.PureShimura.A.ArithmeticPointBoundInputs
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
namespace PureShimura2.BinaryPolynomial2
variable (S : Scheme2)

def GaloisPowerCriterionReduction : Prop := LogarithmExistence → E.BoundedFrobeniusPrime → PadicFrobeniusLift.CoordinateDenominatorBound → StabilizerFixesCentralizerModLevel → hasTranslationInvariantSize.TorsionReductionRigidity → hasTranslationInvariantSize.FixingEndomorphismProperties → hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds → hasTranslationInvariantSize.unipotentGrowth → hasTranslationInvariantSize.EigenDecomposition S → LatticeModel.factorial_power_intertwined_mod_subgroup S → factorial_power_intertwined_mod_subgroup S
def TorsionGenerationReduction : Prop := WeylCompleteReducibility → TraceFormReductiveCriterionAlgClosed → UniformConjugationBound → LogarithmExistence → CoordinateDenominatorBound → poincareSeriesConvergence → NormalizerConjugation → ModPSpanWitness → GaloisTransportOfRealizations → LinearGroup.SiegelModelExists → SourceHypotheses.UnipotentClosureVanishing S → GeometricPointStabilizers.LAdicLieSpanContains S → ModelDescentOverBoundedField S →
  LadicLieAlgebraProperties S → PrimeToPTorsionGeneration S
def RationalTorsionReduction : Prop := LogarithmExistence → E.BoundedFrobeniusPrime → PadicFrobeniusLift.CoordinateDenominatorBound → E.AdicNormalSubgroupNonvanishing → SourceHypotheses.uniformPrimeForSubspacePoints → GeometricPointStabilizers.EffectiveConductorInertiaBound S → E.DiscriminantBoundOfDefinition S → E.unipotentGrowth S → GeometricPointStabilizers.ValuationCenterCountBound S → poincareSeriesConvergence → LadicLieAlgebraProperties S →
  PrimeToPTorsionGeneration S → ConditionalRationalTorsionBound S
def GradedFamilyReduction : Prop := CoordinateDenominatorBound → poincareSeriesConvergence → NormalizerConjugation → ModPSpanWitness → jacobsonEtaleLiftsUnderLocalization → LinearGroup.SelfCorrespondencePreservesLeafSpace → E.uniformPeriodWitnessBound S → ModelDescentOverBoundedField S → PrimeToPTorsionGeneration S → ConditionalRationalTorsionBound S → boundedPrimitiveElementStatement S → existsGradedFamily S

theorem domain_constant_bound_of_components (w : WeylCompleteReducibility) (r : TraceFormReductiveCriterionAlgClosed) (fx : UniformConjugationBound) (size2 : LogarithmExistence) (pr : ChainPropagationBound) (lc : jacobsonEtaleLiftsUnderLocalization) (pl : CoordinateDenominatorBound) (hSurj12 : poincareSeriesConvergence) (re : NormalizerConjugation) (sp : ModPSpanWitness)
    (hFlatRep : GaloisTransportOfRealizations) (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (powAct : GaloisTransportOfLieDomains) (hFixed7 : GaloisTransportOfHomomorphisms) (t1 : StabilizerFixesCentralizerModLevel) (en : Top.boundedAffineSubspaceLift) (s0 : LinearGroup.SiegelModelExists) (ch : E.BoundedFrobeniusPrime) (hPolyLift2 : PadicFrobeniusLift.CoordinateDenominatorBound)
    (coordWeight : E.AdicNormalSubgroupNonvanishing) (exists_model_with_given_periods : SourceHypotheses.uniformPrimeForSubspacePoints) (hrZeroCond : factorial_power_intertwined_mod_subgroup S) (ht : SourceHypotheses.UnipotentClosureVanishing S) (rk : GeometricPointStabilizers.LAdicLieSpanContains S) (hZero5 : GeometricPointStabilizers.EffectiveConductorInertiaBound S) (hDiscBound : E.DiscriminantBoundOfDefinition S)
    (go : E.unipotentGrowth S) (ce : GeometricPointStabilizers.ValuationCenterCountBound S) (hExtStab : E.uniformPeriodWitnessBound S) (a : modelDescentFromInputs S) (b : ladicLieAlgebraFromInputs S) (g : TorsionGenerationReduction S) (t : RationalTorsionReduction S)
    (f : primitiveElementBoundFromInputs S) (c : ValuationCenterFromZeroFree S) (l : GradedFamilyReduction S) (e : kernelLevelFromProductAndThetaBounds S) : Top.DomainConstantBound S :=
  have a := a w pr hFlatRep hAuxInput13
  have b := b size2 powAct hFixed7 t1 hAuxInput13 en hrZeroCond
  have g := g w r fx size2 pl hSurj12 re sp hFlatRep s0 ht rk a b
  have t := t size2 ch hPolyLift2 coordWeight exists_model_with_given_periods hZero5 hDiscBound go ce hSurj12 b g
  e hSurj12 hExtStab (c pl hSurj12 t) (l pl hSurj12 re sp lc hAuxInput13 hExtStab a g t (f w pl g t))

end PureShimura2.BinaryPolynomial2
