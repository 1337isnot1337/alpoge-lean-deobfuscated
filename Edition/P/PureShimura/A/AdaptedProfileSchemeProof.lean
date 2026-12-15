/- Reading edition
Proves that congruence translates landing in an adapted profile set have norm at most
linear in the original point. It uses projective theta invariance and a nilpotent norm
comparison.
-/

import P.PureShimura.N.NilpotentOrbitNormBound
import P.PureShimura.S.SiegelDomainGeometricEstimates
import P.PureShimura.U.UnipotentOrbitBallMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix Complex Filter Topology Metric PureShimura2.L
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
variable {D : Datum2}

theorem rankStructure (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) : AdaptedProfileScheme := fun D a => by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, hE2, hE⟩ := nilpotent_norm_bound_by_projection (D := D)
  obtain ⟨B, hB2, hB⟩ := profile_norm_linear_bound a
  have hCoNormLe : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hCoNormLe _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  refine ⟨B * (1 + D.n * C * (E * C)), fun y hy γ hγ ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have hOneLe : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  rw [mul_assoc]
  refine hB _ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right K0) hOneLe) t (fun j => ⟨t0 j, ?_⟩) x hx _ ht
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', hGReal, ra', e, hg⟩ := exists_inverse_pair_moving_base ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [harm.ad_mulVec_eq_conj ra'.1.2 e']
    exact conj_cube_nilpotent e (by rw [EntrywiseAnalyticAt.Y.ad_intCast3, ← map_pow, pow_three', (a.stabilizer_proj_eq_of_cond_indep j j j).2, map_zero])
  have hAdCubeZero : ad D.L ℂ (permutationTags (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [ad_complexify]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (norm_le_div_of_exists_on_ball hCoNormLe hAdCubeZero z (additional_joint_input_proof a t0 (a.hCompact2.2 hx) hGReal ra' e' (by rw [hg]; exact ht) j)) hE2.le)
  obtain ⟨i, hi⟩ := exists_coord_ge_one_of_ne_zero γ⁻¹ (a.ind.ne_zero j)
  have r := fun i j => (h2 _ (familySize_mul (realAut_inv_of_intAut hγ) hGReal) i j).1
  have e1 : (hgZero2 ℝ γ⁻¹ * g) *ᵥ D.y₀ = y := by
    rw [← mulVec_mulVec, hg, act2, mulVec_mulVec, (cast_integral_matrix_inv_products γ).2, one_mulVec]
  rw [e1] at r
  have k := abs_mulVec_le r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have hBound := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖y‖) / t j by ring, one_le_div₀ z] at hBound
  linarith

end PureShimura2.Z.Lattice5
