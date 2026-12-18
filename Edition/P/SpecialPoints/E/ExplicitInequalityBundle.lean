/- Reading edition
Packages a list of explicit growth inequalities for the component statements into one
structure and derives it from a single global growth hypothesis.
-/

import P.PureShimura.F.FactorialUnitBoundIngredients
import P.PureShimura.E.ExplicitConstantBoundsForGroupStatements

set_option autoImplicit false
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open PureShimura2 PureShimura2.FiniteGrowthAlgebra
structure FiniteGrowthAxioms (F : ℕ → ℕ) : Prop where
  wittVariables : HoldsAt F HyperbolicityFromHeightBounds rfl
  rel : HoldsAt F BoundedSeminormKernelGenerators rfl
  sc : HoldsAt F FrobeniusProjectiveFiltration rfl
  hundred_le_lam : HoldsAt F boundedCommonFieldExtension rfl
  aut : HoldsAt F domainAutomorphismProperties rfl
  bruhat_factorization : HoldsAt F BruhatDecomposition rfl
  exists_decomp4 : HoldsAt F IwasawaDecomposition rfl
  lb : HoldsAt F TwistedCentralizerDenominatorBound rfl
  isActiveSlot : HoldsAt F orbitTransitivityUpToScale rfl
  boxTensor_cosetCountBound : HoldsAt F SecondAuxIndex.CosetCountBound rfl
  boxTensor_smallPointGapAndCounting : HoldsAt F SmallPointGapAndCounting rfl
  rank_four_ingredient_bound : HoldsAt F IwahoriFactorization rfl
  height_condition_of_subgroup_vanishing : HoldsAt F LocalStructureStatement rfl
  fact : HoldsAt F PadicFrobeniusLift.CartanDoubleCosetRefinement rfl
  exists_equivariant_bound : HoldsAt F PadicFrobeniusLift.PolynomialDeformationToTorus rfl
  reg : HoldsAt F GramDeterminantAndGenerationBounds rfl
  hSignSq : HoldsAt F tripleNormLimit rfl
  inv : HoldsAt F InvariantsSeparateCartanOrbits rfl
  pairModel_property : HoldsAt F KummerInertiaRootGeneration rfl
  lang : HoldsAt F FrobeniusTwistedSurjectivity rfl
  nil : HoldsAt F IntegralSemisimpleConjugacy rfl
theorem of_groundRelation {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : FiniteGrowthAxioms F :=
  ⟨wittVariables.to g, rel.to g, smulIntCast.to g, hundred_le_lam.to g, isAut_unipotent_real.to g, bruhat_factorization.to g, exists_decomp4.to g, boxTensor_statement.to g, isActiveSlot.to g, boxTensor_cosetCountBound.to g, boxTensor_smallPointGapAndCounting.to g, rank_four_ingredient_bound.to g, height_condition_of_subgroup_vanishing.to g, boxTensor_boundedStatement.to g,
    exists_equivariant_bound.to g, reg2.to g, hSignSq.to g, inv2.to g, pairModel_property.to g, frobeniusTwistedSurjectivity_bound.to g, empty2.to g⟩

end PureShimuraBounds2.FiniteGrowthAlgebra
