/- Reading edition
Combines the deformation linear bound, holomorphic variation, model existence and
deformation class properties with further inputs to obtain a conclusion about polynomial
families depending on undefined predicates.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
theorem deformation_assembly_of_inputs : DeformationMapLinearBound → FamilyVariesHolomorphically → varietyModelExists → deformationClassProperties → deformationClassMatchesFamily → latticeThetaLocalPeriods := by
  rintro of vals normalizePerm evalCoeffs weightedMonomial n N d J _ θ ⟨m, Γ, Z, ε, K, hθ⟩ k a b U G weightedColumnBlocks s hs
  have h := fun t ht => hθ (G t) (normalizePerm n N k d a b J U G weightedColumnBlocks t ht)
  have pj : ∀ t ∈ U, IsProjectiveEmbedding d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨O, hOSpec, hOSecond, Φ, μ', mt, hOFinal⟩ := weightedMonomial n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) weightedColumnBlocks pj s hs
  obtain ⟨rk, hig⟩ := vals n (Fin m → ℂ) Γ (Z (G s)) (K (G s)) (E k) O (fun t => Z (G t)) (fun t => K (G t)) Φ μ' ∅ mt
  generalize (K (G s)).subspaceRank = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] EllTwo, (K (G t)).P.IsAdaptedBasis2 β ∧
      ∀ ξ μ, IsDeformationClass d (G t) ξ (ε (G t)) μ → θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exists_bounded_bezout_coefficients (selfOpMatrix β ((K (G t)).endoAction μ))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (hOSecond ht)).2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, hOSpec, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, directionalPairing d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exists_bounded_bezout_coefficients (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (evalCoeffs.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) weightedColumnBlocks pj t (hOSecond ht) v).1
    have c := (of n _ Γ _ (K (G t)) r (β t) fr _ μ ((rk t ht).2 v) ((evalCoeffs.1 n N d J _ _ _ _ (pj t (hOSecond ht))).2.2 μ hμ).1).2.1 (hOFinal t ht v μ hμ)
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ProjectiveVarieties2.OperatorModel
