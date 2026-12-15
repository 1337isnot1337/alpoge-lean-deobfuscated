/- Reading edition
Relates the normalized product to its partial product, rewrites the modular ratio as an
explicit cusp-order factor times discriminant quotients, and shows SL2(ℤ) action changes
it only by a q-power near the cusp.
-/

module

public import P.AdditionalResults.P.PartialProductModularInvariance
public import P.AdditionalResults.D.DiscriminantProductsAndLevelWeights
public import P.Consequences.D.DiscriminantRatioModularInvariancePart2
public import P.Consequences.M.ModularJInvariantUnderSLTwoPart2

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

theorem LevelSubspace.IsAdmissible13.map_SL2Z_mul (hψ : ψ.IsAdmissible13 t) (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p) * ψ).IsAdmissible13 t := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  exact hψ.left (h ▸ one_ne_zero)

private lemma IsAdmissibleData.jExponent_SL2Z_invariant (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    (g : SL(2, ℤ)) : jExponent c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = jExponent c ψ m₀ := by
  unfold jExponent
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma normalizedProduct_eq (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    normalizedProduct c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-exponentSum2 0 c ψ m₀) * partialProduct c ψ m₀ τ₁ τ₂ *
      Complex.exp (-singleLogTail 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (singleLogTail 0 c ψ τ₁)
  rw [normalizedProduct, partialProduct, Complex.exp_add, Complex.exp_neg]
  field_simp

theorem IsAdmissibleData.modularRatio_eq_product_formula (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) (τ₁ τ₂ : ℍ) :
    modularRatio c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ firstCuspOrder c ψ m₀ N₀ *
      (partialProduct c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (12 * cuspOrder 0 c ψ none) * scaledDiscriminantProduct 1 c ψ N₀ τ₂) *
        ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * discriminantRatioProduct (ext 0 ψ N₀) τ₁) / (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0) := by
  have hU := H.exp_logTail_eq hψ τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hE := zpow_ne_zero (c ψ 0 0) (div_ne_zero (ModularForm.discriminant_ne_zero τ₁) (pow_ne_zero p hT))
  have he := Complex.exp_ne_zero (singleLogTail 0 c ψ τ₁)
  have hExpMulEqPow : Complex.exp (24 * singleLogTail 0 c ψ τ₁) = Complex.exp (singleLogTail 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hA : qParam p τ₁ ^ exponentSum2 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [modularRatio, normalizedProduct_eq, firstCuspOrder, zpow_sub₀ hT, mul_comm (24 : ℤ), _root_.zpow_mul, zpow_ofNat,
    _root_.zpow_neg, Complex.exp_neg, scaledDiscriminantProduct, chartProduct_add, ← (div_eq_iff hE).2 hU, hExpMulEqPow]
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0 = E at hE ⊢
  generalize (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀ = J
  generalize qParam p τ₁ ^ exponentSum2 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  field_simp

theorem IsAdmissibleData.exists_modularRatio_transform (H : IsAdmissibleData t N₀ m₀ c F) (_ht : t ≠ 0)
    (hψ : ψ.IsAdmissible13 t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      modularRatio c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          firstCuspOrder c ψ m₀ N₀) * modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.exists_partialProduct_SL2Z_invariant hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).IsAdmissible13 t := hψ.map_SL2Z_mul g
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.modularRatio_eq_product_formula hψ', H.modularRatio_eq_product_formula hψ, h0, hY τ₁ hτ₁,
    H.scaled_second_chart_factor_smul hψ g τ₂, ext_mul_left (g := g.1.map ((↑) : ℤ → ZMod p)) (by simp [LargeGaloisImages.H.det_reduce]), modular_j_smul_eq, H.jExponent_SL2Z_invariant hψ g, ← mul_assoc (qParam p τ₁ ^ (_ : ℤ)),
    ← zpow_add₀ hT, sub_add_cancel]

end LargeGaloisImages.E
