/- Reading edition
Combines optimal subvariety, Lie and algebraic height inputs to prove the iterated
statement for any growth function satisfying the ground relation.
-/

import P.Shimura.E.EffectiveCongruenceSubgroupIndices
import P.MixedShimura.L.LevelCosetsAndCoordinatePullbacks

set_option autoImplicit false
namespace ShimuraComponentBounds.EffectiveIndex
theorem secondaryBranch_proof (a : MixedShimura3.OptimalSubvarietyInputs) : BoundedCosetRepresentatives := fun _ _ _ => MixedShimura2.B.ThetaTransformationHypotheses.exists_bounded_level_representatives
  ⟨a.G.f.hLTwo, a.G.f.hSecondAux2, a.G.f.hTangentLift, a.l.hML2, a.l.hOptimalInput, a.l.hSymmetricInput, a.l.hMFourth, a.b.hScaledBasis, a.b.hB1, a.b.scaledBound2⟩
theorem iterated_statement_holds (a : MixedShimura3.OptimalSubvarietyInputs) (x : MixedShimura3.LieAndAnalyticInputs) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (go : MixedShimura2.growthFunctionExists 9) (F : ℕ → ℕ) (f : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) : CompatibleLevelSubgroup F :=
  assemble_effective_index_bound a x algebraic_height_properties go (secondaryBranch_proof a) F f
end ShimuraComponentBounds.EffectiveIndex
