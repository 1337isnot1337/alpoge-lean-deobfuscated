/- Reading edition
Relates a Laurent series embedding to expansion coefficients at a place, characterizes
integral elements by vanishing negative coefficients, and builds derivations sending the
uniformizer to one.
-/

import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LaurentTruncation.LaurentExpansion4

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F)

omit [IsCurveFunctionField k F] in
private theorem coeff_eq_zero_of_lt_order2 {z x : F} {i : ℤ} (hi : i < P.order3 x) : P.laurentCoeff z i x = 0 := by
  unfold Place5.laurentCoeff
  simp [hi]

omit [IsCurveFunctionField k F] in
theorem laurent_coeff_eq_expansion {z : F} (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.laurentExpansion z f)
    (x : F) (i : ℤ) : (φ x).coeff i = P.laurentCoeff z i x := by
  have hb : BddBelow (Function.support fun j => P.laurentCoeff z j x) := by
    refine ⟨P.order3 x, fun j hj => ?_⟩
    by_contra h
    exact hj (coeff_eq_zero_of_lt_order2 P (not_le.mp h))
  have hSuppPWO : (Function.support fun j => P.laurentCoeff z j x).IsPWO := hb.isWF.isPWO
  rw [hφ x]
  unfold Place5.laurentExpansion
  simp [hSuppPWO]

theorem mem_local_ring_iff_neg_coeff_eq_zero (hO : laurentLeadingCoeff) (hPlaceSpec4 : memRingIffUpperTail) {z : F} (hz : P.order3 z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.laurentExpansion z f) (x : F) :
    x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0 := by
  rw [hPlaceSpec4 k F P x]
  constructor
  · rintro (h | h) i hi
    · rw [h, map_zero, HahnSeries.coeff_zero]
    · rw [laurent_coeff_eq_expansion P φ hφ]
      exact coeff_eq_zero_of_lt_order2 P (by omega)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.mp fun hlt => (hO k F P z x hz hx).2 ?_)
      rw [← laurent_coeff_eq_expansion P φ hφ]
      exact h _ hlt

private noncomputable def toIntDerivation (D : Derivation k F F) : Derivation ℤ F F :=
  Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap fun a b => D.leibniz a b

omit [IsCurveFunctionField k F] in
private theorem toIntDerivation_apply (D : Derivation k F F) (x : F) :
    toIntDerivation D x = D x := rfl

theorem exists_normalized_regular_derivation (hD : derivationLaurentCoeffs) {z : F} (hz : P.order3 z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.laurentExpansion z f) (Φ : Frame k F) :
    ∃ δ : Derivation k F F, δ z = 1 ∧ (∀ w ∈ P.R, δ w ∈ P.R) ∧ ∀ h, Φ.D h / Φ.D z = δ h := by
  have hScalarZero : ∀ j : ℤ, P.laurentCoeff z j (0 : F) = 0 := fun j => by
    rw [← laurent_coeff_eq_expansion P φ hφ, map_zero, HahnSeries.coeff_zero]
  have hDz : Φ.D z ≠ 0 := by
    intro h0
    have hb : ∀ c : k, toIntDerivation Φ.D (algebraMap k F c) =
        algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
      rw [toIntDerivation_apply, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
    have h := (hD k F P z (toIntDerivation Φ.D) 0 hz hb).2 Φ.x 0
    rw [toIntDerivation_apply, Φ.hD, toIntDerivation_apply, h0] at h
    simp only [hScalarZero, zero_mul, Finset.sum_const_zero, Derivation.zero_apply, add_zero] at h
    rw [← laurent_coeff_eq_expansion P φ hφ, map_one, HahnSeries.coeff_one] at h
    simp at h
  let δ : Derivation k F F := Derivation.mk' (LinearMap.mulLeft k (Φ.D z)⁻¹ ∘ₗ Φ.D.toLinearMap)
    fun a b => by
      change (Φ.D z)⁻¹ * Φ.D (a * b) = a • ((Φ.D z)⁻¹ * Φ.D b) + b • ((Φ.D z)⁻¹ * Φ.D a)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  have hδ : ∀ h, δ h = (Φ.D z)⁻¹ * Φ.D h := fun h => rfl
  refine ⟨δ, by rw [hδ, inv_mul_cancel₀ hDz], ?_, fun h => by rw [hδ, div_eq_inv_mul]⟩
  have hb : ∀ c : k, toIntDerivation δ (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
    rw [toIntDerivation_apply, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
  have h1 := (hD k F P z (toIntDerivation δ) 0 hz hb).1
  intro w hw
  have hDeltaMem : toIntDerivation δ z ∈ P.R := by
    rw [toIntDerivation_apply, hδ, inv_mul_cancel₀ hDz]
    exact P.R.one_mem
  exact h1.2 hDeltaMem w hw

end ArithmeticCore.ValuedFunctionFields.LaurentTruncation.LaurentExpansion4
