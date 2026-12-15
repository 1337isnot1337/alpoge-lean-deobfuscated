/- Reading edition
Combines a low-degree packing classification, the measure-zero property of Jacobian zero
loci and a finite-fibre transfer to bound integrals of squared Jacobian determinants of
analytic charts over a finitely generated algebra.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DerivationDeterminantIntegralBound
set_option autoImplicit false

noncomputable section
open MeasureTheory Topology MvPolynomial

namespace ProjectiveVarieties2

theorem jacobian_integral_bound_of_transfer : DirectionsIncluded → AreaFormulaBound → IsNegligible → FiniteFiberJacobianTransfer → TranscendentalJacobianIntegralBound := by
  intro _ hFinGen null mapPolyOfCoeffs k L ι _ _ _ _ _ _ B _ z D g fg tb du mulEqZeroOfRange
  by_cases hgZero3 : g = 0
  · exact ⟨0, fun V Θ _ => by simp [hgZero3]⟩
  obtain ⟨Δ, q, m, u, a, R, hAInt, cd, fr⟩ := mapPolyOfCoeffs k L ι B z D g fg tb du mulEqZeroOfRange hgZero3
  refine DerivationDeterminantIntegral.sum_lintegral_jacobian_det_sq_le z g (aeval z Δ) u a R (fun w => eval w (map (algebraMap k ℂ) Δ)) (fun φ => ?_) (fun W U => hFinGen ι W U _ m) (fun U => null ι U _ fun e =>
    hAInt (map_injective _ (algebraMap k ℂ).injective (e.trans (map_zero _).symm))) cd fr
  exact (eval_map _ _ _).trans (comp_aeval_apply z φ Δ).symm

end ProjectiveVarieties2
