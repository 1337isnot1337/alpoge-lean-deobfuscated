/- Reading edition
Proves linearity and differentiability facts for weighted forms and completion
coordinates, then combines boundedness inputs with transported continuity and holomorphy
to show the family of structures varies holomorphically.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties2.OperatorModel

namespace HolomorphicFrameData

theorem mono {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n r : ℕ} {O : Set B}
    {θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} {H H' : B → Set (B → Fin r → ℂ)} (h : FormMatrixRepresentation n r O θ H)
    (hs : ∀ s ∈ O, H' s ⊆ H s) : FormMatrixRepresentation n r O θ H' := by
  refine ⟨h.isOpen, h.comm, h.nil, h.hasSl2Weights_sumNumberOp, fun s hO => ?_⟩
  obtain ⟨C, A, Y, h1, h2, h3, h4, h5, hFrameLast⟩ := h.frame s hO
  exact ⟨C, A, Y, h1, h2, h3, h4, h5, fun Ω hOmegaMem14 => hFrameLast Ω (hs s hO hOmegaMem14)⟩

theorem form_map_affine_of_symm_part {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V) (a : ℂ)
    (X Y Z : E n →L[ℝ] E n) (h : complexLinearPart3 Z = a • complexLinearPart3 X + complexLinearPart3 Y) : G.endoAction Z = a • G.endoAction X + G.endoAction Y := by
  unfold FormFiberModel.endoAction
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : coordProj2 j ∘L complexLinearPart3 Z = a • (coordProj2 j ∘L complexLinearPart3 X) + coordProj2 j ∘L complexLinearPart3 Y := by
    rw [h]
    exact ContinuousLinearMap.ext fun y => rfl
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem T_mem {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : HodgePackage S) : P.T ∈ P.lefschetzSubalgebra := by
  have h : ∀ y ∈ ({P.N, P.L, P.Λ} : Set (S →L[ℂ] S)), y ∈ P.lefschetzSubalgebra := fun y hy => Algebra.subset_adjoin hy
  exact P.lefschetzSubalgebra.add_mem (h _ (by simp)) (P.lefschetzSubalgebra.smul_mem (P.lefschetzSubalgebra.sub_mem (h _ (by simp)) (h _ (by simp))) _)

theorem exists_linearMap_of_smul_add {B F : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] (f : B → F)
    (h : ∀ (a : ℂ) v w, f (a • v + w) = a • f v + f w) : ∃ l : B →ₗ[ℂ] F, ∀ v, l v = f v := by
  have h0 : f 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨⟨⟨f, fun v w => ?_⟩, fun a v => ?_⟩, fun _ => rfl⟩
  · simpa using h 1 v w
  · simpa [h0] using h a v 0

theorem differentiableAt_coord_completion {B S : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {r : ℕ} (b : Fin r → Completion S) (f : B → S) (t : B) (h : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun t => co b (f t : Completion S)) t := by
  refine differentiableAt_pi.2 fun i => ?_
  exact ((innerSL ℂ (b i)).comp (Completion.toComplL : S →L[ℂ] Completion S)).differentiableAt.comp t h

theorem coords_smul {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ} (b : Fin r → Completion S) (c : ℂ)
    (s : S) : co b ((c • s : S) : Completion S) = c • co b (s : Completion S) := by
  funext i
  simp [co, Completion.coe_smul, inner_smul_right]

end HolomorphicFrameData

theorem family_varies_holomorphically_of_inputs : ExtendedLaws → transportedSigmaContinuous → transportedNumberOperatorExpansion → transportedTopFormsHolomorphic → FamilyVariesHolomorphically := by
  intro h v2 v3 hVFour n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 hm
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
  refine ⟨fun t ht => ⟨?_, (hV ⟨t, ht⟩).2.1⟩, fun r b fr => ?_⟩
  · obtain ⟨-, b, fr⟩ := (h.modelsExist n V G (Z t)).2 (K t)
    exact (tr t ht _ b fr).1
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
  refine ⟨fun t => selfOpMatrix (b t) ∘ₗ l t, hθ, ?_⟩
  rcases O.eq_empty_or_nonempty with hO | ⟨t₀, ht₀⟩
  · have no : ∀ t, t ∉ O := fun t => by simp [hO]
    exact ⟨hm.isOpen, fun t ht => absurd ht (no t), fun t ht => absurd ht (no t), fun t ht => absurd ht (no t),
      fun t ht => absurd ht (no t)⟩
  obtain rfl : r = K₀.subspaceRank := (tr t₀ ht₀ r (b t₀) (fr t₀ ht₀)).1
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
  refine HolomorphicFrameData.mono (h.CanonicalFormConstruction B n K₀.subspaceRank O _ _ _ _ hMain) ?_
  rintro s hs x ⟨Ω, hOmegaMem14, rfl⟩
  have top := fun t (ht : t ∈ O) => h.HolomorphicFrameSmoothness n V G (Z t) (K t) (Ω t) (hm.top Ω hOmegaMem14 t ht)
  have hO : ∀ᶠ t in 𝓝 s, t ∈ O := hm.isOpen.mem_nhds hs
  refine ⟨hO.mono fun t ht => ?_, hO.mono fun t ht => ?_⟩
  · have h1 := ((h.filtrationModule (K t).S (K t).P (hPProp t) _ (b t) (fr t ht)).2.2.1 _ (HolomorphicFrameData.T_mem (K t).P)).2
      (((K t).top (Ω t) : (K t).S) : Completion (K t).S)
    have h2 : (K t).P.T.completion (((K t).top (Ω t) : (K t).S) : Completion (K t).S) =
        (((n : ℂ) • (K t).top (Ω t) : (K t).S) : Completion (K t).S) := by
      rw [← (top t ht).2.2.2.1]
      simp
    rw [h2, HolomorphicFrameData.coords_smul] at h1
    exact h1.symm
  · have hONhds : O ∈ 𝓝 t := hm.isOpen.mem_nhds ht
    have h1 := HolomorphicFrameData.differentiableAt_coord_completion b₀ _ t ((hVFour n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp Ω hOmegaMem14).differentiableAt hONhds)
    refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem hONhds fun u hu => ?_)
    exact ((tr u hu _ (b u) (fr u hu)).2.2.2.2.1 _ (top u hu).2.1).symm

end ProjectiveVarieties2.OperatorModel
