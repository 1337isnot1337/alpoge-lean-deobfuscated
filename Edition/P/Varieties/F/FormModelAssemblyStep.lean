/- Reading edition
Combines existence of form models, the deformation linear bound and deformation class
properties with another input to derive a further structural statement about polynomial
families depending on undefined predicates.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
import P.Varieties.L.LinearExtensionAndHilbertEmbedding
set_option autoImplicit false
noncomputable section
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel UniformSpace
namespace ProjectiveVarieties2.OperatorModel

theorem form_model_assembly_of_inputs : FormModelsExist → ModelsExistWithFrame → DeformationMapLinearBound → deformationClassProperties → ThetaRepresentationsExist := by
  intro ge om hMap hBound n N d J
  obtain ⟨m, ⟨Γ⟩⟩ := ge n
  have h1 : ∀ G : J → ComplexPolynomial N, ∃ (Z : KahlerManifold n) (ε : Z.M → SquareMatrix N), (∃ (Z' : KahlerManifold n) (ε' : Z'.M → SquareMatrix N), IsProjectiveEmbedding d G Z' ε') →
      IsProjectiveEmbedding d G Z ε := fun G => by
    by_cases h : ∃ (Z' : KahlerManifold n) (ε' : Z'.M → SquareMatrix N), IsProjectiveEmbedding d G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@KahlerManifold.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε hDataZ using h1
  have K := fun G => (om n _ Γ (Z G)).1.some
  choose b hb using fun G => ((om n _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (modelsInput.nonempty_isometry_to_lp (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → ComplexPolynomial N) →ₗ[ℂ] EllTwo, IsProjectiveEmbedding d G (Z G) (ε G) → ∀ ξ μ, IsDeformationClass d G ξ (ε G) μ →
      θ ξ = ((√((K G).subspaceRank : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (exists_bounded_bezout_coefficients (selfOpMatrix (b G) ((K G).endoAction μ))) := fun G => by
    by_cases h : IsProjectiveEmbedding d G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (hBound.1 n N d J G ξ _ _ h).2
    have f := fun ξ μ compositeMap μ' p q => hMap n _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v compositeMap).2 μ' q).1
    refine (modelsInput.exists_linear_of_relation (fun ξ μ => IsDeformationClass d G ξ (ε G) μ) _ (v 0).1 (fun a ξ μ compositeMap μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a compositeMap μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_comm]
    · rw [(f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)]
  choose θ hθ using h2
  refine ⟨θ, m, Γ, Z, ε, K, fun G h => ⟨hDataZ G h, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (hDataZ G h)⟩

end ProjectiveVarieties2.OperatorModel
