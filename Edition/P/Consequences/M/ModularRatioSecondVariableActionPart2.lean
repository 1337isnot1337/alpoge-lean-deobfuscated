/- Reading edition
Shows that near the first cusp, simultaneous transformation of the matrix and second
argument changes the modular ratio by a predictable power of q.
-/

module
public import P.Consequences.P.PartialProductModularCovariancePart3
public import P.Consequences.S.SingleLogTailDiscriminantProductPart2
public import P.Consequences.D.DiscriminantRatioModularInvariancePart3
public import P.Consequences.M.ModularJInvariantUnderSLTwoPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private lemma det_map_SL_mul (g : SL(2, ℤ)) (ψ : ModMatrix p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma IsAdmissibleData.j_exponent_left_mul_invariant (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) : jExponent c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = jExponent c ψ m₀ := by
  unfold jExponent
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma normalizedProduct_eq (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    normalizedProduct c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-exponentSum2 0 c ψ m₀) * partialProduct c ψ m₀ τ₁ τ₂ *
      Complex.exp (-singleLogTail 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (singleLogTail 0 c ψ τ₁)
  rw [normalizedProduct, partialProduct, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma IsAdmissibleData.modularRatio_eq (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    modularRatio c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ firstCuspOrder c ψ m₀ N₀ *
      (partialProduct c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discriminantTwist 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀) := by
  have hU := H.exp_mul_q_param_eq_discriminant_product_pow ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have hDiscriminantNeZero := ModularForm.discriminant_ne_zero τ₂
  have he := Complex.exp_ne_zero (singleLogTail 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have hExpMulEqPow : Complex.exp (24 * singleLogTail 0 c ψ τ₁) = Complex.exp (singleLogTail 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ firstCuspOrder c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (levelFactor ψ + p)) / (qParam p τ₁ ^ exponentSum2 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((levelFactor ψ : ℤ) + p) = ((N₀ * (levelFactor ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [firstCuspOrder, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * exponentSum2 0 c ψ m₀ = exponentSum2 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (levelFactor ψ + p)) =
      (discriminantTwist 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ /
        Complex.exp (singleLogTail 0 c ψ τ₁) ^ 24 := by
    rw [← hU, hExpMulEqPow]
    field_simp
  have hA : qParam p τ₁ ^ exponentSum2 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [modularRatio, normalizedProduct_eq, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀ = J
  generalize qParam p τ₁ ^ exponentSum2 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * partialProduct c ψ m₀ τ₁ τ₂ ^ 24 *
    discriminantTwist 0 ψ τ₁ ^ N₀ * discriminantTwist 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

theorem IsAdmissibleData.modular_ratio_smul_second_near_cusp (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      modularRatio c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          firstCuspOrder c ψ m₀ N₀) * modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.eventually_partial_product_smul_eq hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := (det_map_SL_mul g ψ).trans hψ
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  rw [H.modularRatio_eq ht hψ', H.modularRatio_eq ht hψ, hY τ₁ hτ₁,
    coordinateRatio_SL2_invariant (hψ ▸ ht) g τ₂, modular_j_smul_eq, H.j_exponent_left_mul_invariant hψ g, ← mul_assoc,
    ← zpow_add₀ hT, sub_add_cancel]

end ArithmeticResults
