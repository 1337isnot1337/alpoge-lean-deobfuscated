/- Reading edition
Shows that exponentials of adjoint matrices of an integral Lie structure intertwine the
adjoint map, using a derivative argument on conjugated curves, and that these exponentials
preserve the Hermitian period domain.
-/

import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.P.PeriodDomainChartSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix NormedSpace
variable {n : ℕ} {L : LieLattice2 n} {𝕂 : Type} [RCLike 𝕂]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (δ : 𝔸)
variable (𝕂) in
theorem continuous_exp_smul : Continuous fun t : 𝕂 => exp (t • δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const δ t).continuousAt
theorem ode_mem_invariant {φ : 𝕂 → 𝔸} (h : ∀ t, HasDerivAt φ (δ * φ t - φ t * δ) t) : exp (-δ) * φ 1 * exp δ = φ 0 := by
  have d : ∀ t : 𝕂, HasDerivAt (fun t : 𝕂 => exp (t • -δ) * φ t * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).fun_mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv
      (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
variable (𝕂) in
include 𝕂 in
theorem exp_neg_mul_exp : exp (-δ) * exp δ = 1 := by
  simpa using ode_mem_invariant δ (φ := fun _ : 𝕂 => 1) fun t => (hasDerivAt_const t 1).congr_deriv (by simp)
theorem conj_exp_of_derivation [FiniteDimensional 𝕂 𝔸] (Φ : 𝔸 →ₗ[𝕂] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp δ) * exp δ = Φ 1 := by
  simpa using ode_mem_invariant δ (φ := fun t : 𝕂 => Φ (exp (t • δ))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)).congr_deriv (h _)
end

section
open scoped Matrix.Norms.Operator
variable (δ : Matrix (Fin n) (Fin n) 𝕂)
theorem continuous_exp_smul_const : Continuous fun t : 𝕂 => exp (t • δ) := continuous_exp_smul 𝕂 δ
theorem exp_mul_exp_neg : exp δ * exp (-δ) = 1 := mul_eq_one_comm.1 (exp_neg_mul_exp 𝕂 δ)
variable {δ} in
theorem exp_intertwines_ad_of_derivation (d : ∀ x, ad L 𝕂 (δ *ᵥ x) = δ * ad L 𝕂 x - ad L 𝕂 x * δ) : harm L (exp δ) := fun x => by
  have : exp (-δ) * ad L 𝕂 (exp δ *ᵥ x) * exp δ = ad L 𝕂 ((1 : Matrix (Fin n) (Fin n) 𝕂) *ᵥ x) :=
    conj_exp_of_derivation (𝕂 := 𝕂) δ ⟨⟨fun M => ad L 𝕂 (M *ᵥ x), fun _ _ => by rw [add_mulVec, ad_add]⟩, fun _ _ => by
      simp only [smul_mulVec, ad_smul, RingHom.id_apply]⟩ fun b => (congrArg _ (mulVec_mulVec x δ b).symm).trans (d _)
  rw [one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul]
end

theorem exp_ad_intertwines_ad (Z : Fin n → 𝕂) : harm L (exp (ad L 𝕂 Z)) := exp_intertwines_ad_of_derivation (ad_bracket_eq_commutator Z)

theorem exp_ad_mem_hermitianDomain {J₀ y : Fin n → ℝ} (Z : Fin n → ℝ) (hy : y ∈ hermitianDomain2 L J₀) : exp (ad L ℝ Z) *ᵥ y ∈ hermitianDomain2 L J₀ := by
  have c : Continuous fun t : ℝ => exp (t • ad L ℝ Z) *ᵥ y := (continuous_exp_smul_const _).matrix_mulVec continuous_const
  have := (isPreconnected_range c).subset_connectedComponentIn (x := y) (F := periodPoints2 L) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← ad_smul]
    exact (exp_ad_intertwines_ad _).periodPoints2 (exp_mul_exp_neg _) (connectedComponentIn_subset _ _ hy))
  rw [hermitianDomain2, connectedComponentIn_eq hy]
  exact this ⟨1, by simp⟩

theorem exp_ad_preserves_domain (D : Datum2) (Z : Vec2 D.n ℝ) : N.isAutomorphismMatrix D (exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, exp (ad D.L ℝ Z) *ᵥ y ∈ D.X :=
  ⟨⟨isUnit_det_of_right_inverse (exp_mul_exp_neg _), exp_ad_intertwines_ad Z⟩, fun _ => exp_ad_mem_hermitianDomain Z⟩

end PureShimura2.L
