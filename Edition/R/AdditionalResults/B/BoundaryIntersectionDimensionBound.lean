/- Reading edition
Uses a stalk Krull dimension bound to show that the number of boundary indices with a
nonempty intersection family is below the scheme dimension parameter.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.V.VanishingCoordinatesAndStalkDimension
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.K.KrullDimensionOfEtaleCharts
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

namespace BoundaryIntersectionDimension

theorem lt_schemeDimNat_of_le_stalk_dim (X : Scheme.{u}) (x : ↥X) (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x))
    (hfin : topologicalKrullDim ↥X ≠ ⊤) : n < schemeDimNat X := by
  have hn' : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := hn
  have hle : ((n : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X :=
    le_trans hn' (stalk_krullDim_le_topKrullDim X x)
  rw [schemeDimNat_eq]
  by_cases hb : topologicalKrullDim ↥X = ⊥
  · rw [hb] at hle
    exact absurd (le_bot_iff.mp hle) WithBot.coe_ne_bot
  · obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [← he] at hle hfin ⊢
    have heNeTop : e ≠ ⊤ := by
      intro hcon
      apply hfin
      rw [hcon]
      simp
    lift e to ℕ using heNeTop with m
    rw [krullDimToNat_coe]
    have hmm : ((m : ℕ∞)).toNat = m := by simp
    rw [hmm]
    have hnm : n ≤ m := by exact_mod_cast hle
    omega

theorem card_lt_dim_of_intersection_member : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ boundaryIntersectionComponents T.boundary J → J.card < schemeDimNat T.scheme := by
  classical
  intro T hT J C hC
  have hC' : IsIrreducible C ∧ C ⊆ (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) ∧
      ∀ C' : Set ↥T.scheme, IsIrreducible C' → C ⊆ C' →
        C' ⊆ (↑(boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) → C' = C :=
    (mem_boundary_components_iff T.boundary J C).mp hC
  obtain ⟨hirr, hsub, -⟩ := hC'
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have hxMemSupport : x ∈ (boundaryIntersectionIdeal T.boundary J).support := hsub hxC
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [mem_support_iff_stalk_ne_top]
    intro htop
    rw [mem_support_iff_stalk_ne_top] at hxMemSupport
    have hle : T.boundary.get j ≤ boundaryIntersectionIdeal T.boundary J := by
      rw [boundary_intersection_ideal_eq]
      exact le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) => T.boundary.get i) j hj
    have h1 := stalk_ideal_mono hle x
    rw [htop] at h1
    exact hxMemSupport (top_le_iff.mp h1)
  obtain ⟨-, hBoundaryProp⟩ := (simple_normal_crossings_iff T.structureMap2 T.boundary).mp hT.hChart8
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := (hBoundaryProp x).exists_adapted_coordinates
  obtain ⟨V, hAffineV, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := hAffineV
  have hex : ∀ j : Fin T.boundary.length, j ∈ J → ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    have haNeNone : a (j : ℕ) ≠ none := by
      intro hj'
      have htop := hnone (j : ℕ) j.isLt hj'
      have hx' := hxj j hj
      rw [List.get_eq_getElem] at hx'
      exact Scheme.IdealSheafData.not_mem_support_of_comap_eq_top _ htop hxU hx'
    exact Option.ne_none_iff_exists'.mp haNeNone
  choose F hStepSpec6 using hex
  have hFInj : Function.Injective
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2) := by
    intro p q h
    have h1 : a (q.1 : ℕ) = some (F p.1 p.2) := by
      rw [hStepSpec6 q.1 q.2]
      exact congrArg Option.some h.symm
    have h2 := hinj (p.1 : ℕ) p.1.isLt (q.1 : ℕ) q.1.isLt (F p.1 p.2) (hStepSpec6 p.1 p.2) h1
    exact Subtype.ext (Fin.val_injective h2)
  have hcard : (J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)).card = J.card := by
    rw [Finset.card_image_of_injective _ hFInj, Finset.card_attach]
  have hmem : ∀ t ∈ J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2),
      (c.restrict2 hVU).coord2 t ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    intro t ht
    obtain ⟨p, -, hFEqT⟩ := Finset.mem_image.mp ht
    have hat : a (p.1 : ℕ) = some t := by
      rw [hStepSpec6 p.1 p.2]
      exact congrArg Option.some hFEqT
    have hU' := hsome (p.1 : ℕ) p.1.isLt t hat
    have hV' := restrict_coordinate_ideal_of_le hVU c _ {t} hU'
    have hx' := hxj p.1 p.2
    rw [List.get_eq_getElem] at hx'
    exact coord_mem_prime_of_coordinate_support hV
      (c.restrict2 hVU) t _ hV' x hxV hx'
  have hChartImage := card_coords_in_prime_le_stalk_dim hV (c.restrict2 hVU) x hxV
    (J.attach.image (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)) hmem
  have hfin : topologicalKrullDim ↥T.scheme ≠ ⊤ := ne_of_lt hT.topologicalKrullDim_lt_top
  have hlt := lt_schemeDimNat_of_le_stalk_dim T.scheme x _ hChartImage hfin
  rwa [hcard] at hlt

theorem card_lt_dim_of_intersection_nonempty (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : Finset (Fin T.boundary.length)) (hIndexJ : (boundaryIntersectionComponents T.boundary J).Nonempty) :
    J.card < schemeDimNat T.scheme := by
  obtain ⟨C, hC⟩ := hIndexJ
  exact card_lt_dim_of_intersection_member T hT J C hC

end BoundaryIntersectionDimension

end SchemeGeometry
