/- Reading edition
Shows that every rational function on a complex abelian variety, pulled back through a
normalized uniformization scaled by an invertible matrix and 1/M, has a holomorphic local
representative on some nonempty open subset.
-/

module
public import P.AbelianHeights.A.AbelianFunctionsAsThetaRatios

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry

namespace AbelianVariety2

variable {F : Type} [Field F]

private def scaledMatrixMap (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (N.mulVecLin ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))

private theorem exists_local_holomorphic_representative (hD : uniformizationHitsOpens) (A : AbelianVariety2 F)
    (σ : F →+* ℂ) {U₀ : A.toOver.left.Opens} (t : Fin A.dim → Γ(A.toOver.left, U₀))
    (u : (Fin A.dim → ℂ) →+ A.points2 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ)
    (hM : 0 < M) (hu : IsNormalizedUniformization t u) (hN : N.det ≠ 0) (f : A.functionField2)
    (V₀ : Set (Fin A.dim → ℂ)) (hOpen33 : IsOpen V₀) (hNonzero : V₀.Nonempty) :
    ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      DifferentiableOn ℂ h V ∧ A.representsLocallyOn (A.scaledMatrixUniformization u N M) f h V := by
  obtain ⟨W, hxW, s, hs⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  set L := scaledMatrixMap A.dim N M
  refine ⟨fun z ↦ sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W s,
    V₀ ∩ {z | ⊤ ≤ (Additive.toMul (A.scaledMatrixUniformization u N M z)).left ⁻¹ᵁ W}, Set.inter_subset_left,
    hOpen33.inter ((hu.isOpenPreimage W s).1.preimage L.continuous), ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hzProp⟩ := hD F A σ U₀ t u N M hM hu hN W this V₀ hOpen33 hNonzero
    exact ⟨z, hz, hzProp⟩
  · exact ((hu.isOpenPreimage W s).2.comp L.differentiableOn (fun z hz ↦ hz)).mono
      Set.inter_subset_right
  · exact ⟨W, inferInstance, s, hs, fun z hz ↦ ⟨hz.2, rfl⟩⟩

end AbelianVariety2

theorem function_field_local_holomorphic : hitsOpensImpliesLocalRepr := by
  intro hD F _ A σ U t u N M hM hu hN f V₀ hOpen33 hNonzero
  exact A.exists_local_holomorphic_representative hD σ t u N M hM hu hN f V₀ hOpen33 hNonzero

end ArithmeticCore.AbelianHeights2
