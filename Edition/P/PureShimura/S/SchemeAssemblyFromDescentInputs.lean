/- Reading edition
Combines theta Galois descent choices, Galois transitivity, special point countability and
inertia finiteness hypotheses to establish scheme-level conditions for every scheme in the
descent framework.
-/

import P.PureShimura.F.FrobeniusLiftCorrespondenceSpecs
import P.PureShimura.F.FrobeniusSplittingReductionFramework
import P.PureShimura.D.DomainFunctionRingAutomorphicData
import P.PureShimura.G.GoodReductionIntermediateStatements
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings
import P.PureShimura.S.SpecialPointsInProductDomains
import P.PureShimura.A.AnalyticAndGaloisHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.IsRelated2
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds Matrix

theorem hyperUltrafilter (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (frameworkInput : F.SpecialPointCountabilityAndDensity)
    (inertia_of_inputs : F.InertiaFiniteness) (theta_congruence_up_to_sign : PureShimura2.isBoundedMeasurable2.LevelThreeActsFreely) (a2 : Siegel2.F.GaloisTransitivity) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : LinearGroup.WronskianNonvanishing) (disjoint_center : LinearGroup.WronskianGaloisEquivariance) (sl : EntrywiseAnalyticAt.automorphicFormsClosure) (du : F.IndependentFormCountBound)
    (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws) : FrobeniusNorm.G.PointCountHypotheses :=
  ⟨hc, ce, cn, height_bound_of_offdiag, hFinMod, overflow_le_bucket_capacity, map_arithmeticAction2, frameworkInput, inertia_of_inputs, theta_congruence_up_to_sign, a2, wo, wz, disjoint_center, sl, du, finiteIndex, hOrderAux, pc, hk⟩
theorem scheme_property_of_descent_choice (c : scaleFactor5.GenusTransferExists) (h : ∀ S, normProduct.GoodReductionAndHeckeBounds S) : SquareMatrix3.ActionPreservesClass := fun D C => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : Scheme2, S.C D = C := ⟨⟨Function.update (fun D => (c D).some) D C⟩, by simp⟩
  obtain ⟨N, hNPos, a⟩ := h S D D
  exact ⟨N, hNPos, fun p hp nd V _ lt => (a p hp nd ⟨V, lt⟩).2.1⟩
theorem scheme_condition_of_galois_inputs (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (S : Scheme2) : normalizationMatrix.ExistsAlgebraicRepresentative S := fun D c 𝔱 T o m b is => by
  have le : D.partner c ≤ 𝔱 := sInf_le b.1.2
  have cm : D.IsSpecialPoint c := ⟨b.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, a', hb, rfl⟩; exact (b.2.1 a).1 (le ha) a' (le hb))⟩
  obtain ⟨a, e, h, -⟩ := is.hVertical
  obtain ⟨s, h⟩ := h (o.sec c)
  have t : normProduct.translateWitt (D := D) (D' := D) 1 c = c := by rw [normProduct.translateWitt, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
  rw [(o.sc c b.1.1).1, t] at h
  by_cases z : ∀ i, T.ev (o.sec c) (m.z i) = 0
  · exact ⟨_, (o.sc c b.1.1).1, fun i => z i ▸ zero_mem _⟩
  obtain ⟨i, n⟩ := not_forall.1 z
  refine ⟨(Units.mk0 _ n)⁻¹ • o.sec c, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc c b.1.1).1, fun l => ?_⟩
  have := m.hOneLeZ2 l (Units.mk0 _ n)⁻¹ (o.sec c)
  simp only [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at this
  rw [this, inv_mul_eq_div, h l, h i, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ n)), ← Finset.prod_div_distrib]
  exact prod_mem fun j _ => PureShimura2.LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs _ three_pos dvd_rfl cm _ _

end PureShimura2.Lattice3.IsRelated2
