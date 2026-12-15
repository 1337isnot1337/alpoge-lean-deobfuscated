/- Reading edition
Combines bounded generators, transported continuity, a number operator expansion and
holomorphic variation of the family to establish the weight property of the family
operator.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.H.HolomorphicVariationOfFamilies

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties2.OperatorModel

theorem family_operator_weight_of_inputs : ExtendedLaws → transportedSigmaContinuous → transportedNumberOperatorExpansion → FamilyVariesHolomorphically → FamilyOperatorWeightProperty := by
  intro h v2 v3 hFour n V _ _ _ G Z₀ B _ _ _ O Z Φ μ 𝓢 hm t₀ ht₀ K₁ r b₁ hTraceSpec v₀
  classical
  obtain ⟨K₀⟩ := (h.modelsExist n V G Z₀).1
  obtain ⟨K, rfl⟩ : ∃ K : ∀ t, SectionHilbertModel G (Z t), K t₀ = K₁ :=
    ⟨Function.update (fun t => (h.modelsExist n V G (Z t)).1.some) t₀ K₁, Function.update_self ..⟩
  have hV := h.classBound n Z₀ B O Z Φ μ 𝓢 hm
  have he : ∀ t, ∃ e : (K t).S →L[ℂ] K₀.S, ∀ ht : t ∈ O, SectionsTransport K₀ (K t) (Φ ⟨t, ht⟩) e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.harmonicTransfer n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  have hEquivExists : ∀ t, ∃ e : K₀.S →L[ℂ] (K t).S, ∀ ht : t ∈ O, SectionsTransport (K t) K₀ (Φ ⟨t, ht⟩).symm e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.harmonicTransfer n V G Z₀ K₀ (Z t) (K t) (Φ ⟨t, ht⟩).symm
        ((h.seriesInput n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 (hV ⟨t, ht⟩).1).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose e he using he
  choose e' hEquivExists using hEquivExists
  have hp : ∀ t : O, SectionsTransport K₀ (K t) (Φ t) (e t) ∧ SectionsTransport (K t) K₀ (Φ t).symm (e' t) := fun t => ⟨he t t.2, hEquivExists t t.2⟩
  have hPProp : ∀ t, (K t).P.IsAdmissible11 := fun t => ((h.modelsExist n V G (Z t)).2 (K t)).1
  obtain ⟨hDefect, b₀, hDefectBase⟩ := (h.modelsExist n V G Z₀).2 K₀
  have iso : ∀ t ∈ O, (K t).P.IsPackageIso K₀.P (e t) (e' t) := fun t ht =>
    (h.EstimateFacts n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (hEquivExists t ht)).1
  have tr := fun t (ht : t ∈ O) (r : ℕ) (b : Fin r → Completion (K t).S) (fr : (K t).P.IsAdaptedBasis2 b) =>
    h.FrameHeight (K t).S (K t).P K₀.S K₀.P (e t) (e' t) r K₀.subspaceRank b b₀ (hPProp t) hDefect (iso t ht) fr hDefectBase
  have endoAction := fun t (ht : t ∈ O) v => h.K1 n V G (Z t) (K t) (μ t v) ((hV ⟨t, ht⟩).2.1 v)
  obtain rfl : r = K₀.subspaceRank := (tr t₀ ht₀ r b₁ hTraceSpec).1
  have hb : ∀ t, ∃ b : Fin K₀.subspaceRank → Completion (K t).S, t ∈ O → (K t).P.IsAdaptedBasis2 b := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨-, b, fr⟩ := (h.modelsExist n V G (Z t)).2 (K t)
      have e1 := (tr t ht _ b fr).1
      generalize (K t).subspaceRank = k at b fr e1
      subst e1
      exact ⟨b, fun _ => fr⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b' fr' using hb
  obtain ⟨b, rfl, fr⟩ : ∃ b : ∀ t, Fin K₀.subspaceRank → Completion (K t).S, b t₀ = b₁ ∧ ∀ t ∈ O, (K t).P.IsAdaptedBasis2 (b t) := by
    refine ⟨Function.update b' t₀ b₁, Function.update_self .., fun t ht => ?_⟩
    by_cases q : t = t₀
    · subst q
      rw [Function.update_self]
      exact hTraceSpec
    · rw [Function.update_of_ne q]
      exact fr' t ht
  have hx : ∀ t, ∃ l : B →ₗ[ℂ] (K t).S →L[ℂ] (K t).S, t ∈ O → ∀ v, l v = (K t).endoAction (μ t v) := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨l, hl⟩ := HolomorphicFrameData.exists_linearMap_of_smul_add (fun v => (K t).endoAction (μ t v)) fun a v w => by
        refine (h.PointwiseActionOperators n V G (Z t) (K t)).2.1 _ _ fun s x => ?_
        have h1 := (endoAction t ht v).1 s x
        have h2 := (endoAction t ht w).1 s x
        have h3 := HolomorphicFrameData.form_map_affine_of_symm_part G a _ _ _ ((hV ⟨t, ht⟩).2.2 a v w x)
        dsimp only at h1 h2 h3 ⊢
        rw [h3, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose l hl using hx
  have hθ : ∀ t ∈ O, ∀ v, (selfOpMatrix (b t) ∘ₗ l t) v = selfOpMatrix (b t) ((K t).endoAction (μ t v)) := fun t ht v => by
    rw [LinearMap.comp_apply, hl t ht v]
  have hCompat : IsPackageFamily O (fun t => (K t).P) (fun t v => (K t).endoAction (μ t v)) (fun t v => (K t).beltramiBarAction (μ t v)) K₀.P e e' :=
    ⟨hm.isOpen, hDefect, fun t _ => hPProp t, iso,
      fun t ht => h.OperatorBounds n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (hEquivExists t ht) (hm.cls ⟨t, ht⟩),
      v2 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp, fun t ht v => (endoAction t ht v).2.2.2.1, fun t ht v => (endoAction t ht v).2.2.2.2.1,
      v3 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp⟩
  have hMain := h.AdjointOps B K₀.S K₀.P O (fun t => (K t).S) (fun t => (K t).P) (fun t v => (K t).endoAction (μ t v))
    (fun t v => (K t).beltramiBarAction (μ t v)) e e' K₀.subspaceRank b b₀ hCompat fr hDefectBase (fun t => selfOpMatrix (b t) ∘ₗ l t) hθ fun s hs =>
      ⟨‖LinearMap.toContinuousLinearMap (l s)‖, fun v => by
        have := (LinearMap.toContinuousLinearMap (l s)).le_opNorm v
        rwa [LinearMap.coe_toContinuousLinearMap', hl s hs v] at this⟩
  have w := hMain.wt t₀ ht₀ v₀
  rw [hθ t₀ ht₀ v₀] at w
  exact w

end ProjectiveVarieties2.OperatorModel
