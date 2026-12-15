/- Reading edition
Combines auxiliary estimates to obtain uniform dimension descent, derives a conditional
Zilber–Pink reduction, and packages it with Galois transport and representation
hypotheses.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions

set_option autoImplicit false
namespace ZilberPinkReduction
open PureShimura2

def UniformDimensionDescentAllSchemes : Prop := ∀ S, uniformDimensionDescent S
def ZilberPinkOfUniformBounds : Prop := (∃ S, uniformKernelLevelBound S ∧ uniformHeightOrSubspace S) → ZilberPink2
theorem uniform_dimension_descent_all_schemes (h : LinearGroup.uniformDescentFromAuxiliaryBounds) (a : AdaptedPolynomialBasis) (b : QuadraticProjectionBound) (c : F.CanonicalHeights2) (d : F.LieDomainTransportByIsomorphism) (e : LinearGroup.FrobeniusNorm) (f : LinearGroup.DominatingRationalVectorExists) (t1 : LinearGroup.HeightSizeComparisons) (t2 : LinearGroup.hMulLe17)
    (hEstimate13 : LinearGroup.hBetaLe5) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (all_statements_of_orthogonal_to_both : LinearGroup.StepDescentProperty) (both_finiteness_of_orthogonality : LinearGroup.relationAxioms) : UniformDimensionDescentAllSchemes := h a b c d e f t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both all_statements_of_orthogonal_to_both both_finiteness_of_orthogonality
theorem zilber_pink_reduction_of_hypotheses (t : Siegel2.F.OptimalFinitenessFromBounds) (spec : LevelThreeSpecialSetSpec) (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) (st : ProjectiveTransfer) (lt : UniformDimensionDescentAllSchemes) (hcLe2 : TorsionBoundReduction) : ZilberPinkOfUniformBounds := fun h =>
  top (fun S => uniformKernelLevelBound S ∧ uniformHeightOrSubspace S) t h spec relfinrank_bounds_of_orbit_card st (fun _ w => w.1) (fun _ w _ => w.2) lt hcLe2
structure ZilberPinkReductionInputs : Prop where
  given : ZilberPinkOfUniformBounds
  conj : PureShimura2.GaloisTransportOfLieDomains
  fn : PureShimura2.GaloisTransportOfHomomorphisms
  torsion_card_eq_of_base_change : PureShimura2.GaloisTransportOfRealizations
  stabilizerLaws : PureShimura2.StabilizerFixesCentralizerModLevel
  special_point_assembly : PureShimura2.LinearGroup.CorrespondenceCommutesWithCentralizer
  leaf : PureShimura2.LinearGroup.positiveRepresentationTraceBounds

end ZilberPinkReduction
