/- Reading edition
Relates two elliptic curves over a number field whose p-torsion is parametrized over a
Galois extension by injective maps, with Galois representations compatible with these
torsion bases.
-/

module
public import P.Consequences.G.GaloisRepresentationOnTorsionPart3
public import P.Consequences.T.TorsionActionMatrixIntertwinerPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
theorem galoisRep_relation_of_torsion_bases {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (W₁ W₂ : WeierstrassCurve K) (hΔ₁ : W₁.Δ ≠ 0)
    (hDiscTwo2 : W₂.Δ ≠ 0) (p : ℕ) [Fact p.Prime]
    (e₁ : (Fin 2 → ZMod p) →+ (W₁.baseChange L).toAffine.Point)
    (e₂ : (Fin 2 → ZMod p) →+ (W₂.baseChange L).toAffine.Point)
    (he₁ : Function.Injective e₁ ∧ ∀ T, p • T = 0 → T ∈ e₁.range)
    (he₂ : Function.Injective e₂ ∧ ∀ T, p • T = 0 → T ∈ e₂.range)
    (ρ₁ ρ₂ : (L ≃ₐ[K] L) →* GL (Fin 2) (ZMod p))
    (hGaloisOne : ∀ (σ : L ≃ₐ[K] L) v, WeierstrassCurve.Affine.Point.map (W' := W₁) (σ : L →ₐ[K] L) (e₁ v) =
      e₁ ((ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v))
    (hGaloisTwo : ∀ (σ : L ≃ₐ[K] L) v, WeierstrassCurve.Affine.Point.map (W' := W₂) (σ : L →ₐ[K] L) (e₂ v) =
      e₂ ((ρ₂ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v))
    (hc : HasCompatibleTorsionBases W₁ W₂ p) :
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det ≠ 0 ∧
      ∀ σ : L ≃ₐ[K] L, ψ * (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p)) = (ρ₂ σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ := by
  obtain ⟨ψ, hψ, h⟩ := exists_torsion_action_intertwiner (L := L) hc e₁ e₂ he₁.1 he₂.1 he₁.2 he₂.2
  exact ⟨ψ, hψ, fun σ => h σ _ _ (hGaloisOne σ) (hGaloisTwo σ)⟩

end ArithmeticResults
