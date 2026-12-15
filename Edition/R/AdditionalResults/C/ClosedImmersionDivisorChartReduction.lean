/- Reading edition
Computes the kernel of the induced divisor immersion in a closed immersion chart, reduces
the codimension parameter by one, and proves the codimension-one case is an isomorphism.
-/

import Mathlib
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.B.BlowupChartsOnStrictTransforms
import R.AdditionalResults.L.LocallyCoordinateClosedEmbeddings
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.ClosedImmersionCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverGeometryAndIdeals
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem comap_subscheme_inclusion_eq_bot {W : Scheme.{u}} (J : W.IdealSheafData) :
    J.comap J.subschemeι = ⊥ := by
  simp [Scheme.IdealSheafData.comap]

theorem card_remove_coordinate (m : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) :
    (centerIndicesAfterDeletion m S a).card = S.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun t _ => complementIndex2 m ({a} : Finset (Fin m)) t) ?_ ?_ ?_
  · intro t ht
    rw [mem_center_indices_after_deletion] at ht
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro hcontra
    exact (complement_index_not_mem m {a} t) (by rw [hcontra]; exact Finset.mem_singleton_self a)
  · intro t₁ _ t₂ _ hEq
    exact (complementIndex2 m ({a} : Finset (Fin m))).injective hEq
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨t, ht⟩ := exists_complement_index m ({a} : Finset (Fin m)) (by simpa using hb1)
    exact ⟨t, mem_after_deletion_of_index_eq m S a hb2 ht, ht⟩

namespace ClosedImmersionChart

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem coverCoordinateIdeal_comap_self (C : ClosedImmersionChart p τ I c) :
    C.hValid5.coverCoordinateIdeal.comap C.hValid5.coverCoordinateIdeal.subschemeι = ⊥ :=
  comap_subscheme_inclusion_eq_bot C.hValid5.coverCoordinateIdeal

theorem divisorImmersion_ker (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.divisorImmersion =
      (Scheme.Hom.ker C.pullbackImmersion).comap C.hValid5.coverCoordinateIdeal.subschemeι := by
  have h := Scheme.Hom.ker_comp C.divisorImmersion C.hValid5.coverCoordinateIdeal.subschemeι
  rw [C.divisor_immersion_comp_inclusion] at h
  rw [h, comap_map_of_closed_immersion]

theorem divisorImmersion_codim_pred (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    IsLocallyCoordinateSubspace (C.hValid5.coverCoordinateIdeal.subschemeι ≫ C.proj ≫ p) C.divisorImmersion
      (c - 1) := by
  intro x
  obtain ⟨i, y, hy⟩ :=
    CoordinateCoverResolution.CoordinateCoverData.exists_component_preimage C.hValid5 (C.pullbackImmersion.base x)
  have hImageMem : C.pullbackImmersion.base x ∈ C.hValid5.componentOpen i := by
    rw [← hy]
    exact Set.mem_range_self y
  have hBaseImageMem : C.hValid5.coverProjection.base (C.pullbackImmersion.base x) ∈ C.hValid5.opens i := by
    rw [← hy]
    exact CoordinateCoverResolution.CoordinateCoverData.projection_component_mem_open C.hValid5 i y
  have h1 : τ.base (C.pullbackProjection.base x)
      = C.hValid5.coverProjection.base (C.pullbackImmersion.base x) := by
    have h0 : C.pullbackProjection ≫ τ = C.pullbackImmersion ≫ C.proj := Limits.pullback.condition
    have h2 := congrArg (fun f : C.pullbackScheme ⟶ X' => f.base x) h0
    simpa using h2
  rcases C.adapted i with ⟨-, hAway⟩ | ⟨n, ch, S, j, hcard, hjMem12, hKerEq14, hloc⟩
  · exfalso
    refine hAway (C.pullbackProjection.base x) ?_
    rw [h1]
    exact hBaseImageMem
  · have hAffine : IsAffineOpen (C.hValid5.componentOpen i) :=
      CoordinateCoverResolution.CoordinateCoverData.is_affine_open_component C.hValid5 i (C.hOpensAffine i)
    have hKSLe : Scheme.Hom.ker C.pullbackImmersion
        = (Scheme.Hom.ker τ).comap C.hValid5.coverProjection := C.ker_pullback_immersion_eq_comap
    have hH : restrictIdeal2 C.hValid5.coverCoordinateIdeal (C.hValid5.componentOpen i) =
        (C.hValid5.componentChart i ch).coordinateIdeal {j} := by
      rw [CoordinateCoverResolution.CoordinateCoverData.restrict_cover_coordinate_ideal C.hValid5 i,
        CoordinateCoverResolution.CoordinateCoverData.component_chart_coordinate_ideal C.hValid5 i ch {j}, hloc]
    have h2 := CoordinateCoverResolution.CoordinateCoverData.restrict_projection_comap
      C.hValid5 i (Scheme.Hom.ker τ)
    have h3 := CoordinateCoverResolution.CoordinateCoverData.component_chart_coordinate_ideal C.hValid5 i ch S
    have hRestrictEq : restrictIdeal2 (Scheme.Hom.ker C.pullbackImmersion) (C.hValid5.componentOpen i) =
        (C.hValid5.componentChart i ch).coordinateIdeal S := by
      rw [hKSLe, h3]
      exact h2.trans (by rw [hKerEq14])
    have hb : C.hValid5.coverCoordinateIdeal.subschemeι.base (C.divisorImmersion.base x)
        = C.pullbackImmersion.base x := by
      have h4 := congrArg (fun f : C.pullbackScheme ⟶ C.hValid5.coverScheme => f.base x)
        C.divisor_immersion_comp_inclusion
      simpa using h4
    refine ⟨C.hValid5.coverCoordinateIdeal.subschemeι ⁻¹ᵁ C.hValid5.componentOpen i, ?_,
      n - ({j} : Finset (Fin n)).card,
      (C.hValid5.componentChart i ch).coordinateSubschemeChart hAffine C.hValid5.coverCoordinateIdeal {j} hH,
      centerIndicesAfterDeletion n S j, ?_, ?_⟩
    · show C.hValid5.coverCoordinateIdeal.subschemeι.base (C.divisorImmersion.base x) ∈
        C.hValid5.componentOpen i
      rw [hb]
      exact hImageMem
    · rw [card_remove_coordinate n S j hjMem12, hcard]
    · rw [C.divisorImmersion_ker]
      exact coordinate_ideal_on_hypersurface (C.hValid5.componentChart i ch)
        hAffine (Scheme.Hom.ker C.pullbackImmersion) C.hValid5.coverCoordinateIdeal S j hRestrictEq hH

theorem divisorImmersion_iso_of_codim_one (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] (hc : c = 1) :
    IsIso C.divisorImmersion := by
  have hKSLe : Scheme.Hom.ker C.pullbackImmersion
      = (Scheme.Hom.ker τ).comap C.hValid5.coverProjection := C.ker_pullback_immersion_eq_comap
  have hKerEq : Scheme.Hom.ker C.pullbackImmersion = C.hValid5.coverCoordinateIdeal := by
    rw [hKSLe]
    refine CoordinateCoverResolution.CoordinateCoverData.ideal_eq_of_component_comap_eq C.hValid5 (fun i => ?_)
    have e1 : C.hValid5.coverCoordinateIdeal.comap (C.hValid5.componentInclusion i)
        = C.hValid5.ideals3 i :=
      CoordinateCoverResolution.CoordinateCoverData.comap_cover_coordinate_ideal C.hValid5 i
    have e2 : ((Scheme.Hom.ker τ).comap C.hValid5.coverProjection).comap
          (C.hValid5.componentInclusion i)
        = restrictIdeal2 (Scheme.Hom.ker τ) (C.hValid5.opens i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        CoordinateCoverResolution.CoordinateCoverData.component_inclusion_comp_projection C.hValid5 i]
    rw [e1, e2]
    rcases C.adapted i with ⟨hloc, hAway⟩ | ⟨n, ch, S, j, hcard, hjMem12, hKerEq14, hloc⟩
    · rw [hloc]
      exact restrict_ker_eq_top_of_disjoint τ (C.hValid5.opens i) hAway
    · have hS : S = {j} := by
        have h1 : S.card = 1 := by rw [hcard, hc]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        rw [Finset.mem_singleton] at hjMem12
        rw [hjMem12]
      rw [hKerEq14, hloc, hS]
  have hKerBot : Scheme.Hom.ker C.divisorImmersion = ⊥ := by
    rw [C.divisorImmersion_ker, hKerEq, C.coverCoordinateIdeal_comap_self]
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hKerBot

end ClosedImmersionChart

end SchemeGeometry

end
