/- Reading edition
Shows normalized theta size is positive on the domain. Combining local invertibility with
the dependency statement, it transfers derivative bounds of theta coordinates to chart
coordinates.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain
import P.PureShimura.I.IteratedDerivativeBoundCalculus
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.Z.wittDen
open Matrix Filter Topology Metric PureShimura2.H
open Siegel2.F (embed2)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice)

theorem theta_size_pos {D : Datum2} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 M y} (b : D.Base M θ 𝒯) (h : y ∈ D.X) :
    0 < thetaMonomialSum D θ 𝒯 y := by
  obtain ⟨T, m, n⟩ := b.model.ratIndicator y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 (b.model.ne y h))⟩
theorem aevalTower_aeval_scaled (dep : PowerGrowthBound) (hTheta25 : ThetaChartLocalInvertibility) : GrowthStatement := fun D κ _ θ 𝒯 k b f c v₁ h i m => by
  obtain ⟨ε, e, ε0, hTheta25⟩ := hTheta25 D κ θ 𝒯 k b f c v₁ h
  obtain ⟨n, hN⟩ := inverse_coords_deriv_bound i c.N
  obtain ⟨q, a, q0, a0, dep⟩ := dep D κ θ 𝒯 b (e * (n * m))
  refine ⟨q, n * m, a⁻¹ * (2 * 3 / ε) ^ (n * m), q0, fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have hDRat : hasFamilySizeWithAdvice D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.basis_change_bijective_surjective d.1).1.1),
    L.realMatrix_mul_ad_eq_ad_mul d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, hTwoPowLe, hResidueLift, hQuintic⟩ := hTheta25 _ _ (Lattice5.familySize_mul hDRat ht) rfl
  have E := theta_size_pos b (hDRat.2 _ y)
  simp only [← mulVec_mulVec] at p1 p2 hTwoPowLe hResidueLift hQuintic
  refine ⟨α, i₀, d, p2, fun s A v w x hA hV e0 x1 hj => ?_⟩
  subst e0
  refine ⟨_, one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith)), (hN s A w v _ 3 x hA hV (by positivity) p1 (by norm_num)
    x1).2 _ hTwoPowLe (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => (hResidueLift u z).trans' (norm_le_pi_norm _ (I j))) hQuintic
      fun j => hj (I j), (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, modularAction]
  congr 2
  field_simp

end PureShimura2.Z.wittDen
