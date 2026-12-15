/- Reading edition
Shows a field automorphism fixing the curve coefficients commutes with negation, slope and
addition formulas, hence respects the elliptic curve group law on related point pairs.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

open scoped Classical

namespace GaloisAdditionCompatible

variable {W : WeierstrassCurve AlgebraicNumbers2} {σ : AlgebraicNumbers2 ≃ₐ[ℚ] AlgebraicNumbers2}

theorem neg_y_galois_conj (hW : W.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W) (x y : AlgebraicNumbers2) :
    W.toAffine.negY (σ x) (σ y) = σ (W.toAffine.negY x y) := by
  have h := WeierstrassCurve.Affine.map_negY (W' := W.toAffine) (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) x y
  rw [show W.toAffine.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W.toAffine from hW] at h
  exact h

theorem slope_galois_conj (hW : W.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W) (x₁ x₂ y₁ y₂ : AlgebraicNumbers2) :
    W.toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  have h := WeierstrassCurve.Affine.map_slope (W := W.toAffine) (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) x₁ x₂ y₁ y₂
  rw [show W.toAffine.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W.toAffine from hW] at h
  exact h

theorem add_x_galois_conj (hW : W.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W) (x₁ x₂ ℓ : AlgebraicNumbers2) :
    W.toAffine.addX (σ x₁) (σ x₂) (σ ℓ) = σ (W.toAffine.addX x₁ x₂ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addX (W' := W.toAffine) (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) x₁ x₂ ℓ
  rw [show W.toAffine.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W.toAffine from hW] at h
  exact h

theorem add_y_galois_conj (hW : W.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W) (x₁ x₂ y₁ ℓ : AlgebraicNumbers2) :
    W.toAffine.addY (σ x₁) (σ x₂) (σ y₁) (σ ℓ) = σ (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addY (W' := W.toAffine) (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) x₁ y₁ x₂ ℓ
  rw [show W.toAffine.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = W.toAffine from hW] at h
  exact h

end GaloisAdditionCompatible

open GaloisAdditionCompatible WeierstrassCurve.Affine in
theorem galois_addition_compatible_holds : GaloisAdditionCompatible := by
  intro W σ hW P Q P' Q' hP hQ
  rcases hP with ⟨rfl, rfl⟩ | ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  · simpa only [zero_add] using hQ
  rcases hQ with ⟨rfl, rfl⟩ | ⟨x₂, y₂, h₂, h₂', rfl, rfl⟩
  · simp only [add_zero]
    exact Or.inr ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · refine Or.inl ⟨Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq (by rw [hxy.1]) ?_⟩
    rw [hxy.2, neg_y_galois_conj hW]
  · have hxy' : ¬(σ x₁ = σ x₂ ∧ σ y₁ = W.toAffine.negY (σ x₂) (σ y₂)) := by
      rintro ⟨hx, hy⟩
      rw [neg_y_galois_conj hW] at hy
      exact hxy ⟨σ.injective hx, σ.injective hy⟩
    have hN : W.toAffine.Nonsingular (σ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))
        (σ (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) := by
      rw [← add_x_galois_conj hW, ← add_y_galois_conj hW, ← slope_galois_conj hW]
      exact nonsingular_add h₁' h₂' hxy'
    refine Or.inr ⟨_, _, _, hN, Point.add_some hxy, ?_⟩
    rw [Point.add_some hxy']
    simp only [Point.some.injEq]
    rw [slope_galois_conj hW, add_x_galois_conj hW, add_y_galois_conj hW]
    exact ⟨rfl, rfl⟩

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
