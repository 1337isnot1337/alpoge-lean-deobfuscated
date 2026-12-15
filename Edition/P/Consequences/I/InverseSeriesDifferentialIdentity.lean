/- Reading edition
Shows that compositional inversion preserves the specified formal differential condition
at j0 equal to 0 or 1728 while replacing the parameter by its reciprocal.
-/

module

public import P.Consequences.S.SpecialJAdaptedLiftIntegralityCriteria

@[expose] public section

namespace ArithmeticResults

open PowerSeries

private theorem subst_inverse_of_right_inverse {K : Type} [Field K] {φ ψ : K⟦X⟧}
    (h0 : constantCoeff φ = 0) (h1 : coeff 1 φ ≠ 0) (h : PowerSeries.subst φ ψ = X) :
    PowerSeries.subst ψ φ = X := by
  have hu : IsUnit (coeff 1 φ) := h1.isUnit
  have hχ : HasSubst (φ.substInvOfIsUnit hu) := HasSubst.substInvOfIsUnit φ hu
  have hr : PowerSeries.subst (φ.substInvOfIsUnit hu) φ = X :=
    φ.subst_substInvOfIsUnit_right h0 hu
  have key := subst_comp_subst_apply (R := K) (HasSubst.of_constantCoeff_zero' h0) hχ ψ
  rw [h, subst_X hχ, hr, X_subst] at key
  rw [← key]
  exact hr

private theorem inverse_derivative_identity {K : Type} [Field K] (x y a b c p q r : K⟦X⟧)
    (H : (2 * a * c - 3 * b ^ 2) * (y ^ 2 * (y - 1728) ^ 2 * (x ^ 2 * (x - 1728) ^ 2)) +
        a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
        a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2))
    (h1 : a * p = 1) (h2 : b * p ^ 3 = -q) (h3 : c * p ^ 4 + 3 * b * p ^ 2 * q = -r) :
    (2 * p * r - 3 * q ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
        p ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
      p ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) := by
  linear_combination (-p ^ 6) * H +
    (2 * c * p ^ 5 * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p ^ 2 * (a * p + 1) * (a ^ 2 * p ^ 2 + 1) *
        ((x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) -
      p ^ 4 * (a * p + 1) * ((y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2))) * h1 +
    2 * p * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * h3 -
    3 * (b * p ^ 3 + q) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * h2

theorem series_condition_of_subst_inverse : SpecialJAdaptedLiftInverse := by
  intro K _ _ j₀ u φ ψ _ hu hφ hPsiNonneg hψφ
  obtain ⟨hPhiNonneg, hφ1, hPhiEq13⟩ := hφ
  have hψ : HasSubst ψ := HasSubst.of_constantCoeff_zero' hPsiNonneg
  have hφψ : PowerSeries.subst ψ φ = X := subst_inverse_of_right_inverse hPhiNonneg (hφ1 ▸ hu) hψφ
  set σ := substAlgHom (R := K) hψ with hσ
  have hSigmaApply2 : ∀ f : K⟦X⟧, σ f = PowerSeries.subst ψ f := fun f => by
    rw [hσ, coe_substAlgHom]
  have chain : ∀ f : K⟦X⟧, derivative (σ f) = σ (derivative f) * derivative ψ := fun f => by
    rw [hSigmaApply2, hSigmaApply2, derivative_subst hψ]
  have h1 : σ (derivative φ) * derivative ψ = 1 := by
    rw [← chain, hSigmaApply2, hφψ, derivative_X]
  have hb : derivative (σ (derivative φ)) = σ (derivative (derivative φ)) * derivative ψ :=
    chain _
  have hc : derivative (σ (derivative (derivative φ))) =
      σ (derivative (derivative (derivative φ))) * derivative ψ := chain _
  have h2 : σ (derivative (derivative φ)) * derivative ψ ^ 3 = -derivative (derivative ψ) := by
    have e := congrArg derivative h1
    rw [Derivation.leibniz, hb, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
    linear_combination derivative ψ * e - derivative (derivative ψ) * h1
  have h3 : σ (derivative (derivative (derivative φ))) * derivative ψ ^ 4 +
      3 * σ (derivative (derivative φ)) * derivative ψ ^ 2 * derivative (derivative ψ) =
      -derivative (derivative (derivative ψ)) := by
    have e := congrArg derivative h2
    rw [Derivation.leibniz, Derivation.leibniz_pow, hc, map_neg, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul] at e
    linear_combination e
  have hX : σ X = ψ := by rw [hSigmaApply2, subst_X hψ]
  have hPhiAux3 : σ φ = X := by rw [hSigmaApply2, hφψ]
  have hC : σ (C (j₀ : K)) = C (j₀ : K) := by rw [hSigmaApply2, subst_C]; rfl
  have H := congrArg σ (hPhiEq13 _ _ rfl rfl)
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hX, hPhiAux3, hC] at H
  have hcc : ∀ f : K⟦X⟧, constantCoeff (σ f) = constantCoeff f := fun f => by
    rw [hSigmaApply2]
    exact constantCoeff_subst_of_constantCoeff_zero hPsiNonneg f
  have hd : ∀ f : K⟦X⟧, constantCoeff (derivative f) = coeff 1 f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp
  have hu1 : u * coeff 1 ψ = 1 := by
    have e := congrArg constantCoeff h1
    rwa [map_mul, hcc, hd, hd, hφ1, map_one] at e
  refine ⟨hPsiNonneg, eq_inv_of_mul_eq_one_right hu1, fun x y hx hy => ?_⟩
  subst hx hy
  exact inverse_derivative_identity _ _ _ _ _ _ _ _ H h1 h2 h3

end ArithmeticResults
