/- Reading edition
Bundles the arithmetic and analytic hypotheses into one structure and derives the final
statements from the extension data by chaining previously established assembly lemmas.
-/

import P.MixedShimura.T.ThetaShiftGaloisRelations
import P.MixedShimura.N.NormalizerHeightBoundAssembly
import P.MixedShimura.G.GaloisTransportOfNormalizerDimension

set_option autoImplicit false
namespace MixedShimura2.MixedArithmeticBounds
open MixedShimura2.Special2

structure CombinedHypotheses : Prop where
  h0 : GlobalSections2
  h1 : HeightAxioms
  n1 : hNPos4
  neg_one_zpow_mul_self3 : ApproximateQuadraticFormPrinciple
  nz : ThetaNonvanishing4
  p1 : hMulBound6
  hRelStep2 : hProductNonneg2
  rel : BoundedSeminormKernelGenerators
  cartanForm_map_one : ThetaSiegelLemma
  theta_structure_properties : ThetaStructureProperties
  hE4_2 : TranslationBoundForExponentials
  equivC : ThetaSymmetry
  matrixBlock : BoundedBasisChangeSpanning
  pt : MixedArithmeticStatement
  dg : HeightTransfer4
  c1 : PointMorphisms
  c2 : hTwoLeC
  hE5_2 : ConjugatedNormalizerSizeBound
  beta : MixedArithmeticBounds.TraceExponentialBounds

theorem exists_small_admissible_lie (x : Ext) (h : CombinedHypotheses) : UniformFrobeniusCondition :=
  mixed_bounds_from_normalizer x h.h0 h.h1 h.hE4_2 h.beta h.c2 (relationSpaceConjugacy_of_ext x) (height_bound2 x) h.hE5_2 (arithmetic_bound_assembly x h.h0 h.h1 h.n1 h.equivC h.matrixBlock h.pt h.dg
    (progression2 h.h0 h.h1 h.n1 h.neg_one_zpow_mul_self3 h.nz h.hRelStep2 (complement_mul_add h.h1 h.p1 h.cartanForm_map_one) h.theta_structure_properties h.rel) (arithmetic_estimates_of_ext x) (quadratic_extension_from_ext x) h.c1)

theorem main_of_ext (x : Ext) : GaloisTransportOfNormalizer := normalizer_dim_transport x (height_bound2 x)

end MixedShimura2.MixedArithmeticBounds
