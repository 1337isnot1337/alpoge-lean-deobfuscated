/- Reading edition
Defines upward closure of étale identity charts among admissible subgroups and two
implication chains packaging level, torsion and Hecke hypotheses into conclusions for
every admissible scheme setup.
-/

import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.F.FrobeniusSplittingReductionFramework
import P.PureShimura.A.ArithmeticPointBoundInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius

def EtaleChartUpwardClosed : Prop := ForAllGaloisExtensions fun _ m V _ => ∀ A A', logT m A' → m.EtaleIdentityChart V A' → A' ≤ A → A ≤ m.Γ → m.EtaleIdentityChart V A
def LevelEtaleMainAssembly : Prop := isBoundedMeasurable2.ModelTransitionBounds → GoodPointStatement → EtaleChartUpwardClosed → LocalFrobLiftFromOrbit → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound → BoundedWeightEigenbasis → DiagonalTorsionMultiplicative → CongruenceSubgroupLevelData → GeneralFrobAndReductionSpec → CoprimeSimilitudeZpowersSpec → GeneralPrimePowerOrbit → LevelSubgroupEtaleReduction → BoundedDiagonalTorsion →
  ∀ S, normProduct.GoodReductionAndHeckeBounds S → normalizationMatrix.ExistsSplitFrobModelLift S
def HeckeSecondaryAssembly : Prop := normProduct.boundedCommonFieldExtension → SplitPrimeAllLevelHeckeSpec → ∀ S, normProduct.GoodReductionAndHeckeBounds S → GeometricPointStabilizers.EffectiveConductorInertiaBound S

end PureShimura2.Lattice3
