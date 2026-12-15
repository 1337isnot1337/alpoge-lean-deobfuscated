/- Reading edition
Combines the frame change and polynomial frame constructions with previously established
estimates and period decompositions to supply three general results for embeddings.
-/

import P.Shimura.F.FramePolynomialsAndPeriodCoordinates
import P.Shimura.P.PeriodFrameDeterminantPolynomial
import P.Shimura.P.PolynomialFramesAndPeriodDecomposition
import P.Shimura.M.MixedShimuraInputPackages

set_option autoImplicit false
namespace MixedShimura3.PeriodFrames
theorem den (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (idealUnit : domainAutomorphismProperties) : ThetaHeightBoundOfGeneratingSet := fun _ _ _ h₀ _ _ _ _ e =>
  exists_frame_polynomial_transformation_law e a.l.hML2 a.l.hOptimalInput a.l.hSymmetricInput a.l.hMFourth a.G.f.hCoefficientNorm a.G.f.hLTwo x.hc x.height_condition_of_subgroup_vanishing idealUnit h₀
theorem assemble_polynomial_frame_result (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (idealUnit : domainAutomorphismProperties) : polynomialFrameExists := fun _ _ _ h₀ _ _ _ _ e _ h =>
  ⟨fun _ _ => exists_invertible_frame_change idealUnit h₀, exists_polynomial_frame_at_point e idealUnit h₀ a.l.hMFourth x.hc x.height_condition_of_subgroup_vanishing h⟩
theorem imag_part_invariant_aut (a : OptimalSubvarietyInputs) (idealUnit : domainAutomorphismProperties) : linearPeriodDecomposition := fun _ _ _ h₀ _ _ _ _ e => period_decomposition_with_frames e a.l.hML2 a.l.hMFourth a.G.f.hCoefficientNorm idealUnit h₀
end MixedShimura3.PeriodFrames
