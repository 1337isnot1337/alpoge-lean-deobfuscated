/- Reading edition
Combines the arithmetic family inputs, a modular relation from a defect drop, finite order
of rational phases and existence of form models to derive a further family result.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.L.LinearExtensionAndHilbertEmbedding
set_option autoImplicit false
noncomputable section
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel UniformSpace
namespace ProjectiveVarieties2.OperatorModel
theorem modular_defect_assembly : CoverAndFamilyInputs → representableThetaExists := by
  intro o n N d a J
  have om := o.modelsExist
  have hGenerated := o.FormFiber
  obtain ⟨m, ⟨𝒢⟩⟩ := o.hOneLe11 n
  have h1 : ∀ G : J → ComplexPolynomial N, ∃ (Z Y : KahlerManifold n) (ε : Z.M → SquareMatrix N) (Γ : Z.M → ℂ) (π : Y.M → Z.M) (Ω : Y.M → ℂ),
      (∃ (Z' : KahlerManifold n) (ε' : Z'.M → SquareMatrix N) (Γ' : Z'.M → ℂ), IsProjectiveEmbedding d G Z' ε' ∧ IsCoverDatum a Z' Γ') → IsProjectiveEmbedding d G Z ε ∧ IsCyclicCover a Z Γ Y π Ω := fun G => by
    by_cases h : ∃ (Z' : KahlerManifold n) (ε' : Z'.M → SquareMatrix N) (Γ' : Z'.M → ℂ), IsProjectiveEmbedding d G Z' ε' ∧ IsCoverDatum a Z' Γ'
    · obtain ⟨Z, ε, Γ, p, q⟩ := h
      obtain ⟨Y, π, Ω, r⟩ := o.rootCoveringExists n a Z Γ q
      exact ⟨Z, Y, ε, Γ, π, Ω, fun _ => ⟨p, r⟩⟩
    · have Z : KahlerManifold n := @KahlerManifold.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim
      exact ⟨Z, Z, fun _ => 0, fun _ => 0, id, fun _ => 0, fun q => (h q).elim⟩
  choose Z Y ε Γ π Ω hDataZ using h1
  have K := fun G => (om n _ 𝒢 (Y G)).1.some
  choose b hb using fun G => ((om n _ 𝒢 (Y G)).2 (K G)).2
  have ι := fun r => (modelsInput.nonempty_isometry_to_lp (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → ComplexPolynomial N) →ₗ[ℂ] EllTwo, IsProjectiveEmbedding d G (Z G) (ε G) ∧ IsCyclicCover a (Z G) (Γ G) (Y G) (π G) (Ω G) → ∀ ξ μ, IsDeformationClass d G ξ (ε G) μ →
      θ ξ = ((√((K G).subspaceRank : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (exists_bounded_bezout_coefficients (selfOpMatrix (b G) ((K G).endoAction (μ ∘ π G)))) := fun G => by
    by_cases h : IsProjectiveEmbedding d G (Z G) (ε G) ∧ IsCyclicCover a (Z G) (Γ G) (Y G) (π G) (Ω G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (o.cellDecomposition.1 n N d J G ξ _ _ h.1).2
    have c := (o.flatCharts n a _ _ _ _ _ h.2).2.2.2.2.1
    have f := fun ξ μ compositeMap μ' p q => hGenerated n _ 𝒢 _ (K G) _ _ (hb G) (μ ∘ π G) (μ' ∘ π G) ((c _).1 ((v ξ).2 μ p).1) ((c _).1 ((v compositeMap).2 μ' q).1)
    refine (modelsInput.exists_linear_of_relation (fun ξ μ => IsDeformationClass d G ξ (ε G) μ) _ (v 0).1 (fun t ξ μ compositeMap μ' p q => ⟨_, ((v ξ).2 μ p).2.2 t compositeMap μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [show (t • μ + μ') ∘ π G = t • (μ ∘ π G) + μ' ∘ π G from rfl, ((f _ _ _ _ p q).1 t).2, map_add, map_add, map_add, map_smul, map_smul,
        map_smul, smul_add, smul_comm]
    · have e := (c (μ - μ')).2.1 (((v 0).2 μ p).2.1 μ' q)
      rw [show (μ - μ') ∘ π G = μ ∘ π G - μ' ∘ π G from rfl] at e
      rw [(f _ _ _ _ p q).2.1 e]
  choose θ hθ using h2
  refine ⟨θ, m, 𝒢, Z, Y, ε, Γ, π, Ω, K, fun G h => ⟨(hDataZ G h).1, (hDataZ G h).2, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (hDataZ G h)⟩
end ProjectiveVarieties2.OperatorModel
