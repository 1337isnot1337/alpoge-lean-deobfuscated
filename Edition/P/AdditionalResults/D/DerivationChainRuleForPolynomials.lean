/- Reading edition
Proves that a derivation applied to a polynomial evaluation expands as a sum over
variables of derivative values times evaluated partial derivatives, with a helper for
coordinate variables.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.T.ThreeModuleDependencyBundle
import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits
import P.AdditionalResults.C.ConeDerivationsAndValuationBounds
import P.AdditionalResults.P.PolynomialTaylorBoundsAndJacobianCovers
import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace SupplementaryConditions.DerivationChainRule2
open MvPolynomial NumberField Filter IntermediateField BoundContext ArithmeticBackground
open EffectiveAlgebra.Vojta (Bounded2)
theorem sum_pderiv_X_mul {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

section
open Module EffectiveAlgebra.Vojta
end

variable {Ω : Type} [Field Ω]
theorem derivation_aeval_chain_rule10 {R τ : Type} [CommRing R] [Algebra R Ω] [Fintype τ] (D : Derivation R Ω Ω) (ξ : τ → Ω)
    (P : MvPolynomial τ ℤ) : D (aeval ξ P) = ∑ l, D (ξ l) * aeval ξ (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, eq_intCast (algebraMap ℤ Ω), Derivation.map_intCast]
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have := sum_pderiv_X_mul ξ (fun l => D (ξ l)) k (aeval ξ p)
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm (aeval ξ p), this, mul_left_comm (ξ k)]
    exact add_comm _ _

end SupplementaryConditions.DerivationChainRule2
