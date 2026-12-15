/- Reading edition
Represents generated submodules as matrix images of constrained stacks and factors a
homomorphism through a surjective homomorphism whenever it respects its fibers.
-/

module

public import P.Auxiliary.P.ProductAndQuotientSubmoduleSystems
public import P.Auxiliary.G.GraphDefinedEndomorphismAlgebra
import P.Auxiliary.G.GeneratedSubmodulePresentations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem Generated.exists_gaussian_dim {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : Generated 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.stack U ⊓ Sub.comap2 k ⊥).map p := (SubmoduleGraphs.matched_generated_of_generated h).fin
end SubmoduleModel
theorem SubmoduleModel.Hom.exists_factor_of_surjective {R : Type} [CommRing R] {M N P : SubmoduleModel.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.app_sup, hχ, hχ, hχ, ψ.app_sup]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.app_inf, hχ, hχ, hχ, ψ.app_inf]
  · change χ ι _ = _
    rw [← φ.app_top, hχ, ψ.app_top]
  · change χ ι _ = _
    rw [← φ.app_bot, hχ, ψ.app_bot]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.mapCompat, hχ, hχ, ψ.mapCompat]
  · change χ _ _ = (χ _ _).comap2 t
    rw [← φ.comapComm, hχ, hχ, ψ.comapComm]

end AuxiliaryTheory
