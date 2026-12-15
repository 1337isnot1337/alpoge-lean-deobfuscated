/- Reading edition
Proves a chain rule. If the derivative of u equals d times the derivative of τ, then under
a Laurent series embedding the formal derivatives satisfy the same relation.
-/

import P.Curves.L.LaurentDerivativeDifferentials
import P.Curves.B.BoundedDegreeParameterFramework

noncomputable section
namespace ArithmeticCore.SmoothCurveData.ShiftChainCondition
open LaurentSeries (derivative)
open scoped LaurentSeries

theorem derivation_chain_rule_holds : LaurentDerivativeCompatibility := by
  intro F K E _ _ _ _ σ Θ τ u d hΘ h
  let _ : Algebra K E⸨X⸩ := Θ.toAlgebra
  let _ : Algebra F E⸨X⸩ := (Θ.comp (algebraMap F K)).toAlgebra
  have _ : IsScalarTower F K E⸨X⸩ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hSmulEq : ∀ (a : K) (f : E⸨X⸩), a • f = Θ a * f := fun a f => Algebra.smul_def a f
  have hF : ∀ c : F, Θ (algebraMap F K c) = algebraMap E _ (σ c) := fun c => RingHom.congr_fun hΘ c
  have hsF : ∀ (c : F) (f : E⸨X⸩), c • f = σ c • f := fun c f => by
    rw [← jacobian_deriv_bounds_proof.algebraMap_mul_eq_smul, ← hF]
    exact Algebra.smul_def c f
  let L : K →ₗ[F] E⸨X⸩ :=
    { toFun := fun u => derivative E (Θ u)
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, hF, jacobian_deriv_bounds_proof.algebraMap_mul_eq_smul, map_smul, hsF] }
  let δ : Derivation F K E⸨X⸩ := Derivation.mk' L (fun a b => by
    change derivative E (Θ (a * b)) = a • derivative E (Θ b) + b • derivative E (Θ a)
    rw [map_mul, jacobian_deriv_bounds_proof.derivative_mul3, hSmulEq, hSmulEq])
  let φ := δ.liftKaehlerDifferential
  have hφ : ∀ u, φ (KaehlerDifferential.D F K u) = derivative E (Θ u) := fun u =>
    δ.liftKaehlerDifferential_comp_D u
  rw [← hφ, h, map_smul, hφ, hSmulEq]

end ArithmeticCore.SmoothCurveData.ShiftChainCondition
