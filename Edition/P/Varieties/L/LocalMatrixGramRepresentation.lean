/- Reading edition
Shows that locally in the parameter, the Hermitian pairing of the family sections equals a
normalized pairing of finite matrix-valued representatives, using the arithmetic family
inputs.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
theorem local_matrix_gram_representation : CoverAndFamilyInputs → thetaInnerProductLocalForm := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, hθ⟩ k U G hGWeighted s hs
  have hOracle := o.cellDecomposition
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.holomorphicCharts n N _ d a 0 J _ _ hGWeighted t ht
    obtain ⟨e, γ, -, c⟩ := hGWeighted.canonical
    obtain ⟨Γ', q, -⟩ := o.hOneLeY6 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ t ∈ U, IsProjectiveEmbedding d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  have up := fun t (ht : t ∈ U) => (o.flatCharts n a _ _ _ _ _ (h t ht).2.1).2.2.2.2.1
  obtain ⟨O, hAffineSpec, hLocalSpec, Φ, μ', mt, hMuSpec, hRootsMem⟩ := o.combinedBound5 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) hGWeighted pj rfl
    (fun t => Γ (G t)) (fun t ht => (h t ht).2.1.compat15) s hs
  choose Ψ hΨ using fun t : O => o.selectionChain n a _ _ _ _ _ (h t (hLocalSpec t.2)).2.1 _ _ _ _ _ (Φ t) (h s hs).2.1 (hRootsMem t)
  have mt' := (o.selectionBoundImplies n (Z (G s)) (E k) O (fun t => Z (G t)) Φ μ' mt).2 a (Γ (G s)) (Y (G s)) (π (G s)) (Ω (G s))
    (fun t => Γ (G t)) (fun t => Y (G t)) (fun t => π (G t)) (fun t => Ω (G t)) Ψ (h s hs).2.1 (fun t ht => (h t (hLocalSpec ht)).2.1) hΨ
  obtain ⟨rk, hig⟩ := o.HolomorphicFrameData n (Fin m → ℂ) 𝒢 (Y (G s)) (K (G s)) (E k) O (fun t => Y (G t)) (fun t => K (G t)) Ψ
    (fun t v => μ' t v ∘ π (G t)) ∅ mt'
  generalize (K (G s)).subspaceRank = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] EllTwo,
      (K (G t)).P.IsAdaptedBasis2 β ∧ ∀ ξ μ, IsDeformationClass d (G t) ξ (ε (G t)) μ →
        θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exists_bounded_bezout_coefficients (selfOpMatrix β ((K (G t)).endoAction (μ ∘ π (G t))))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (hLocalSpec ht)).2.2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, hAffineSpec, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, directionalPairing d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exists_bounded_bezout_coefficients (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (hOracle.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) hGWeighted pj t (hLocalSpec ht) v).1
    have hDiffProp : IsGloballyDbarExact (μ' t v ∘ π (G t) - μ ∘ π (G t)) := (up t (hLocalSpec ht) (μ' t v - μ)).2.1 (hMuSpec t ht v μ hμ)
    have c := (o.FormFiber n _ 𝒢 _ (K (G t)) r (β t) fr _ (μ ∘ π (G t)) ((rk t ht).2 v)
      ((up t (hLocalSpec ht) μ).1 ((hOracle.1 n N d J _ _ _ _ (pj t (hLocalSpec ht))).2.2 μ hμ).1)).2.1 hDiffProp
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ProjectiveVarieties2.OperatorModel
