/- Reading edition
Defines a k-linear functional on adelic repartitions by summing local residues of α·dx
over all places, proving finiteness and additivity, and obtains a differential vanishing
on the divisor of x.
-/

import P.ExplicitBounds.G.GlobalResidueSumViaRationalSubfield

section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace ArithBounds.FunctionFields2

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

private theorem localResidue_zero {x : F} (hx : isSeparatingParameter k x) (P : Place2 k F) :
    derivativeResidue k x P 0 = 0 :=
  residue_zero_of_regular hx P (by simp)

private theorem localResidue_eq_zero_of_le_divisor {x : F} (hx : isSeparatingParameter k x) {D : Divisor3 k F}
    {α : Place2 k F → F} (hα : α ∈ boundedAdeleSpace D) {P : Place2 k F} (hP : D P ≤ differentialDivisor k x P) :
    derivativeResidue k x P (α P) = 0 := by
  refine residue_zero_of_regular hx P ?_
  rw [map_mul]
  rcases eq_or_ne (dualDerivation k P.u x) 0 with hd | hd
  · simp [hd]
  have hJointEq2 : differentialOrder k x P = P.ord2 (dualDerivation k P.u x) := rfl
  rw [differential_divisor_apply hx P, hJointEq2] at hP
  calc P.1 (α P) * P.1 (dualDerivation k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.ord2 (dualDerivation k P.u x)) := by
        rw [← P.v_eq_sum_V hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem localResidue_support_finite {x : F} (hx : isSeparatingParameter k x) {α : Place2 k F → F}
    (hα : α ∈ adeleSpace k F) : (Function.support fun P => derivativeResidue k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - differentialDivisor k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (localResidue_eq_zero_of_le_divisor hx hD (by omega))

private def residueSumFunctional {x : F} (hx : isSeparatingParameter k x) : (adeleSpace k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : Place2 k F, derivativeResidue k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, derivativeResidue_add hx]
    exact finsum_add_distrib (localResidue_support_finite hx α.2) (localResidue_support_finite hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, residue_const_mul hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

theorem exists_residue_sum_differential {x : F} (hx : isSeparatingParameter k x) :
    ∃ ω : (Place2 k F → F) →ₗ[k] k, IsDifferentialWithDivisor ω (differentialDivisor k x) ∧
      ∀ α ∈ adeleSpace k F, ω α = ∑ᶠ P : Place2 k F, derivativeResidue k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (adeleSpace k F).restrictScalars k) (residueSumFunctional hx)
  have e' : ∀ α ∈ adeleSpace k F, ω α = ∑ᶠ P : Place2 k F, derivativeResidue k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (constant_mem_adeles f)).trans (finsum_derivativeResidue_eq_zero hx f), fun D => ⟨?_, ?_⟩⟩,
    e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : dualDerivation k P.u x ≠ 0 := (separating_iff_deriv_ne_zero (uniformizer_is_separating P)).1 hx
    have hJointEq2 : differentialOrder k x P = P.ord2 (dualDerivation k P.u x) := rfl
    rw [differential_divisor_apply hx P, hJointEq2] at hP
    have hα : Pi.single P (P.u⁻¹ * (dualDerivation k P.u x)⁻¹) ∈ boundedAdeleSpace D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.uniformizer_spec.1, Q.v_eq_sum_V hd,
          ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : derivativeResidue k x P (P.u⁻¹ * (dualDerivation k P.u x)⁻¹) = 1 := by
      have hu : derivativeResidue k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using residue_uniformizer_zpow (k := k) P (-1)
      simp only [derivativeResidue, zpow_neg_one, deriv_self_of_separating (uniformizer_is_separating P), mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, localResidue_zero hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      localResidue_eq_zero_of_le_divisor hx hα (Finsupp.le_def.1 hle P)

end ArithBounds.FunctionFields2
