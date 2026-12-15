/- Reading edition
Combines the j-function analytic facts, surjectivity and the local and cusp sector covers
to show each relevant variety is covered by finitely many sector images plus a finite set.
-/

import Mathlib
import P.AdditionalResults.S.SectorPiecesInUpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P

open Filter Topology UpperHalfPlane Metric SectorCovers
open scoped MatrixGroups Modular

theorem finite_sector_cover_of_covers (hJ1 : JInvariantProperties) (hJ2 : JSurjective) (hCover38 : LocalCurveParametrizations) : FiniteCurveCover := by
  classical
  intro n V ⟨i, hi⟩
  obtain ⟨Y, hY2, hYSpec14, hYProperty3, hYBound19, -⟩ := hCover38.2 n V i hi
  choose rhoBound hRhoEval nbhdSet hFiberFinite hBetaSpec5 hLocalDecomp hRadiusSpec2 using hCover38.1 n V i hi
  let U : ℂ → Set ℂ := fun z0 => if h : z0 ∈ upperHalf then ball z0 (rhoBound z0 h) else Set.univ
  let K : Set ℂ := UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain Y
  have hK : IsCompact K :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe
  have hKSub : K ⊆ upperHalf := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  obtain ⟨t, hTSub, hcov⟩ := hK.elim_nhds_subcover U (fun z0 hzMem9 => by
    have h := hKSub hzMem9
    simp only [U, dif_pos h]
    exact ball_mem_nhds z0 (hRhoEval z0 h))
  let nbhdSet2 : ℂ → Set (UpperHalfPlaneParametrization n) := fun z0 => if h : z0 ∈ upperHalf then nbhdSet z0 h else ∅
  refine ⟨hY2 ∪ ⋃ z0 ∈ t, nbhdSet2 z0, ?_, ?_, ⋃ z0 ∈ t, {x | x ∈ V.V ∧ x i = jComplex z0}, ?_, ?_⟩
  · refine hYSpec14.union (t.finite_toSet.biUnion fun z0 _ => ?_)
    simp only [nbhdSet2]
    split_ifs with h
    exacts [hFiberFinite z0 h, Set.finite_empty]
  · intro β hβ
    rcases hβ with hβ | hβ
    · exact (hYProperty3 β hβ).1
    · simp only [Set.mem_iUnion] at hβ
      obtain ⟨z0, -, hβ⟩ := hβ
      simp only [nbhdSet2] at hβ
      split_ifs at hβ with h
      · exact hBetaSpec5 z0 h β hβ
      · exact absurd hβ (Set.notMem_empty _)
  · exact t.finite_toSet.biUnion fun z0 _ => V.fibre i hi (jComplex z0)
  · intro x hx
    obtain ⟨tau, hJTau⟩ := hJ2 (x i)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd tau
    have hτ : jScaled (g • tau) = x i := by rw [(hJ1.2.1 g tau).1, hJTau]
    let z : Fin n → ℂ := fun k =>
      if k = i then ((g • tau : ℍ) : ℂ) else ((Classical.choose (hJ2 (x k)) : ℍ) : ℂ)
    have hzMem : ∀ k, z k ∈ upperHalf := by
      intro k
      simp only [z]
      split_ifs
      exacts [(g • tau).im_pos, (Classical.choose (hJ2 (x k))).im_pos]
    have hzMapsToX : jMap z = x := by
      funext k
      simp only [jMap, z]
      split_ifs with hk
      · subst hk
        rw [jComplex_coe, hτ]
      · rw [jComplex_coe, Classical.choose_spec (hJ2 (x k))]
    have hzi : z i = ((g • tau : ℍ) : ℂ) := by simp [z]
    have hxV : jMap z ∈ V.V := hzMapsToX ▸ hx
    have key : ∀ β : UpperHalfPlaneParametrization n, ∀ u ∈ R, ∀ γ : Fin n → SL(2, ℤ), z = act2 γ (β.β u) →
        x ∈ jMap '' (β.β '' R) := by
      intro β u hu γ h
      refine ⟨β.β u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← hzMapsToX, h, jMap_arithmeticAction hJ1 γ (fun k => sector_mem_upper β (fundStrip_subset_upper hu) k)]
    by_cases hY : Y < (g • tau).im
    · obtain ⟨β, hβ, u, hu, γ, -, h⟩ := hYBound19 z hzMem hxV (by rw [hzi]; exact hY)
      exact Or.inr (Set.mem_biUnion (Or.inl hβ) (key β u hu γ h))
    · have hSmulMemK : ((g • tau : ℍ) : ℂ) ∈ K := ⟨g • tau, ⟨hg, not_lt.mp hY⟩, rfl⟩
      have h0 := hcov hSmulMemK
      simp only [Set.mem_iUnion] at h0
      obtain ⟨z0, hzMem6, hzMem9⟩ := h0
      have hzCond := hKSub (hTSub z0 hzMem6)
      simp only [U, dif_pos hzCond] at hzMem9
      by_cases heq : ((g • tau : ℍ) : ℂ) = z0
      · left
        exact Set.mem_biUnion hzMem6 ⟨hx, by rw [← heq, jComplex_coe, hτ]⟩
      · have h1 : 0 < ‖z i - z0‖ := by
          rw [hzi]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have h2 : ‖z i - z0‖ < rhoBound z0 hzCond := by
          rw [hzi, ← dist_eq_norm]
          exact hzMem9
        obtain ⟨β, hβ, u, hu, γ, -, h⟩ := hLocalDecomp z0 hzCond z hzMem hxV h1 h2
        refine Or.inr (Set.mem_biUnion (Or.inr ?_) (key β u hu γ h))
        exact Set.mem_biUnion hzMem6 (by simp only [nbhdSet2, dif_pos hzCond]; exact hβ)

end ModularUnlikelyIntersections.P
