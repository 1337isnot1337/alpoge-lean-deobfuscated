/- Reading edition
Derives boundary pullback hypotheses from boundary intersection assumptions and
preservation of ideal orders under flat maps, then specializes to smooth morphisms.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.M.MonomialBoundaryInvariantPullback
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MonomialInvariant

theorem BoundaryPullbackHypotheses.of_flat_order_preserving (hBasic : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullbackOverField Y k' q g).Valid3)
    (hSplit23 : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), orderAt (A.comap g) y = orderAt A (g y)) :
    BoundaryPullbackHypotheses T Y k' q g := by
  refine ⟨?_, ?_, ?_, hSplit23⟩
  · exact fun J 𝒞 h𝒞 hCover => hBasic.componentUnionIdeal_comap_flat T hT Y k' q g hT' J 𝒞 h𝒞 hCover
  · exact fun J => hBasic.component_fieldPullback_maps_to T hT Y k' q g hT' J
  · exact fun J => hBasic.exists_component_fieldPullback_over T hT Y k' q g hT' J

theorem BoundaryPullbackHypotheses.of_smooth (hBasic : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth g] (_hq : g ≫ T.structureMap2 = q)
    (hT' : (T.pullbackAlong Y q g).Valid3) :
    BoundaryPullbackHypotheses T Y T.base q g := by
  have : AlgebraicGeometry.Flat g := inferInstance
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hT.smooth
  have hPullbackProp : (T.pullbackOverField Y T.base q g).Valid3 := by
    rw [ResolutionProblem.pullback_over_same_field_eq]
    exact hT'
  refine BoundaryPullbackHypotheses.of_flat_order_preserving hBasic T hT Y T.base q g hPullbackProp ?_
  intro A y
  exact order_at_comap_smooth T.base T.structureMap2 g A y

theorem smooth_boundary_pullback_of_intersection (hBasic : BoundaryIntersectionHypotheses.{u}) :
    OrderLocusMonomialPullbackComparison.{u} := by
  refine monomial_comparison_of_pullback_hyps hBasic ?_
  intro T hT Y q h hSmooth hq hT'
  have : AlgebraicGeometry.Smooth h := hSmooth
  exact BoundaryPullbackHypotheses.of_smooth hBasic T hT.valid Y q h hq hT'.valid

theorem boundary_comparison_of_intersection (hBasic : BoundaryIntersectionHypotheses.{u}) :
    smoothPullbackInvariantComparison.{u} :=
  monomial_comparison_of_order_locus (smooth_boundary_pullback_of_intersection hBasic)

end MonomialInvariant

end SchemeGeometry

end
