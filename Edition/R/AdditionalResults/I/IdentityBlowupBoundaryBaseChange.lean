/- Reading edition
Uses factorization and identity blowup hypotheses to compare transformed ideals and
remaining boundaries under smooth pullback, field extension, and pullback away from the
selected component.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformAwayFromCenter
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.M.MarkedTransformsAlongReindexedPullbacks
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

private theorem map_comap_id {W : Scheme.{u}} (l : List W.IdealSheafData) :
    List.map (fun D : W.IdealSheafData => D.comap (𝟙 W)) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

private theorem take_erase_idx_append_singleton {α : Type*} (A : List α) (e : α) (j n : ℕ)
    (hj : j < A.length) (hn : n = A.length - 1) :
    List.take n ((A ++ [e]).eraseIdx j) = A.eraseIdx j := by
  subst hn
  have hlen : (A.eraseIdx j).length = A.length - 1 := by
    rw [List.length_eraseIdx, if_pos hj]
  rw [List.eraseIdx_append_of_lt_length hj, ← hlen, List.take_left]

private theorem take_erase_idx_of_eq_length_sub_one {α : Type*} (A : List α) (j n : ℕ) (hj : j < A.length)
    (hn : n = A.length - 1) : List.take n (A.eraseIdx j) = A.eraseIdx j := by
  subst hn
  refine List.take_of_length_le ?_
  rw [List.length_eraseIdx, if_pos hj]

private theorem top_ideal_sheaf_pow {Y : Scheme.{u}} (m : ℕ) :
    (⊤ : Y.IdealSheafData) ^ m = ⊤ := by
  rw [← Scheme.IdealSheafData.one_eq_top, one_pow]

private theorem comap_exceptional_quotient_of_factor {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A F : X.IdealSheafData) (F' : Y.IdealSheafData) (m : ℕ) (hF' : F' = F.comap g)
    (hCartier2 : isEffectiveCartierIdeal F') (hex : ∃ B : X.IdealSheafData, F ^ m * B = A) :
    divideByIdealPower (A.comap g) F' m = (divideByIdealPower A F m).comap g := by
  have hFactor43 : F ^ m * divideByIdealPower A F m = A := pow_mul_residual_of_exists A F m hex
  have hComapFactor : F' ^ m * (divideByIdealPower A F m).comap g = A.comap g := by
    rw [hF', ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul, hFactor43]
  have hFactorPow : F' ^ m * divideByIdealPower (A.comap g) F' m = A.comap g :=
    pow_mul_residual_of_exists (A.comap g) F' m ⟨_, hComapFactor⟩
  exact (hCartier2.pow m).mul_left_cancel2 (hFactorPow.trans hComapFactor.symm)

private theorem flat_pullback_erased_strict_boundary {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hX : AlgebraicGeometry.IsNoetherian X) (hY : AlgebraicGeometry.IsNoetherian Y)
    (hFlat3 : AlgebraicGeometry.Flat g)
    (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z) (Z' : Y.IdealSheafData) (hZ' : Z' = Z.comap g)
    (B : List X.IdealSheafData) (E : List Y.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (List.map (fun D => D.comap g) B) E)
    (j : ℕ) (hj : j < B.length) (hIndexLt7 : j < E.length)
    (hTakeEq2 : List.take (j + 1) E = List.take (j + 1) (List.map (fun D => D.comap g) B)) :
    ResolutionProblem.BoundaryEquiv
      (List.take (E.length - 1)
        ((List.map (strictTransformIdeal (𝟙 Y) Z') (List.map (fun D => D.comap (𝟙 Y)) E)
          ++ [exceptionalIdeal (𝟙 Y) Z']).eraseIdx j))
      (List.map (fun D => D.comap g)
        (List.take (B.length - 1)
          ((List.map (strictTransformIdeal (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
            ++ [exceptionalIdeal (𝟙 X) Z]).eraseIdx j))) := by
  have := hX
  have := hY
  have := hFlat3
  subst hZ'
  have hst : ∀ D : X.IdealSheafData,
      (strictTransformIdeal (𝟙 X) Z D).comap g
        = strictTransformIdeal (𝟙 Y) (Z.comap g) (D.comap g) := fun D =>
    strictTransform_comap_flat (𝟙 X) g (𝟙 Y) g
      (CategoryTheory.IsPullback.id_vert g) Z D hDataZ
  have hcomp : List.map ((fun D : X.IdealSheafData => D.comap g)
        ∘ strictTransformIdeal (𝟙 X) Z) B
      = List.map (strictTransformIdeal (𝟙 Y) (Z.comap g))
          (List.map (fun D : X.IdealSheafData => D.comap g) B) := by
    rw [List.map_map]
    exact List.map_congr_left (fun D _ => hst D)
  rw [map_comap_id, map_comap_id,
    take_erase_idx_append_singleton (List.map (strictTransformIdeal (𝟙 Y) (Z.comap g)) E)
      (exceptionalIdeal (𝟙 Y) (Z.comap g)) j (E.length - 1) (by simpa using hIndexLt7) (by simp),
    take_erase_idx_append_singleton (List.map (strictTransformIdeal (𝟙 X) Z) B)
      (exceptionalIdeal (𝟙 X) Z) j (B.length - 1) (by simpa using hj) (by simp),
    ← List.eraseIdx_map, List.map_map, hcomp]
  refine ((ResolutionProblem.BoundaryEquiv.map (strictTransformIdeal (𝟙 Y) (Z.comap g))
    (strict_transform_ideal_top (𝟙 Y) (Z.comap g)) hBoundaryEquiv).erase_idx_of_take_eq j ?_).symm
  rw [← List.map_take, ← List.map_take, ← List.map_take, hTakeEq2, List.map_take]

theorem identity_transform_smooth_pullback
    (hInduction12 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundaryComponentIdeal T j hj ^ T.mult = T.ideal)
    (hPrincipal4 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
        ∀ (E' : List Y.IdealSheafData),
          ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
            T.OrderBoundedByMult →
            boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = (boundaryComponentIdeal T j hj).comap h →
              identityBlowupTransformIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 =
                (identityBlowupTransformIdeal T j hj).comap h := by
  intro T hV Y q h hSmooth31 hq E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV' hO hpre
  have hOrdLe : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) :=
    (ResolutionProblem.order_bounded_by_mult_iff T).1 hO
  have hex : ∃ B : T.scheme.IdealSheafData, boundaryComponentIdeal T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := hInduction12 T hV hOrdLe j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have hCartier2 : isEffectiveCartierIdeal (boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7) := by
    have hb := hPrincipal4 ((T.pullbackAlong Y q h).withBoundary E') hV' j hIndexLt7
    have hc := exceptionalIdeal_isLocallyPrincipal hb
    rwa [exceptional_ideal_eq_comap, Scheme.IdealSheafData.comap_id] at hc
  have key := comap_exceptional_quotient_of_factor h T.ideal (boundaryComponentIdeal T j hj)
      (boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7) T.mult hpre hCartier2 hex
  simp only [identityBlowupTransformIdeal, exceptional_ideal_eq_comap, Scheme.IdealSheafData.comap_id]
  exact key

theorem identity_boundary_smooth_pullback
    (hBoundedOrderCase : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundaryComponentIdeal T j hj ^ T.mult = T.ideal)
    (hPrincipal4 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
        ∀ (E' : List Y.IdealSheafData),
          ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
            T.OrderBoundedByMult →
            boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = (boundaryComponentIdeal T j hj).comap h →
              ResolutionProblem.BoundaryEquiv
                (List.take (E'.length - 1)
                  ((identityBlowupBoundary ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7).eraseIdx j))
                (List.map (fun D => D.comap h)
                  (List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j))) := by
  intro T hV Y q h hSmooth31 hq E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV' hO hpre
  have hsmooth : AlgebraicGeometry.Smooth h := hSmooth31
  have hBoundaryMap2 : (T.pullbackAlong Y q h).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary :=
    ResolutionProblem.pullback_along_boundary T Y q h
  rw [hBoundaryMap2] at hBoundaryEquiv hTakeEq2
  exact flat_pullback_erased_strict_boundary h hV.is_noetherian hV'.is_noetherian inferInstance
    (boundaryComponentIdeal T j hj) (hPrincipal4 T hV j hj)
    (boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7) hpre
    T.boundary E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2

theorem identity_transform_comap_off_center
    (hInduction12 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundaryComponentIdeal T j hj ^ T.mult = T.ideal)
    (hIdentityBlowup : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (boundaryComponentIdeal T j hj).comap h = ⊤) :
    (identityBlowupTransformIdeal T j hj).comap h = (identityPullbackIdeal T).comap h := by
  have hex : ∃ B : T.scheme.IdealSheafData, boundaryComponentIdeal T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := hInduction12 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have hFactor43 : boundaryComponentIdeal T j hj ^ T.mult * divideByIdealPower T.ideal (boundaryComponentIdeal T j hj) T.mult = T.ideal :=
    pow_mul_residual_of_exists T.ideal (boundaryComponentIdeal T j hj) T.mult hex
  have hComapFactor := congrArg (fun I : T.scheme.IdealSheafData => I.comap h) hFactor43
  simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow, htop,
    top_ideal_sheaf_pow, Scheme.IdealSheafData.top_mul] at hComapFactor
  simp only [identityBlowupTransformIdeal, identityPullbackIdeal, exceptional_ideal_eq_comap,
    Scheme.IdealSheafData.comap_id]
  exact hComapFactor

theorem identity_boundary_comap_off_center
    (hBoundedOrderCase : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundaryComponentIdeal T j hj ^ T.mult = T.ideal)
    (hIdentityBlowup : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (boundaryComponentIdeal T j hj).comap h = ⊤) :
    ResolutionProblem.BoundaryEquiv
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j)))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j))) := by
  have hNoetherian : AlgebraicGeometry.IsNoetherian T.scheme := hV.is_noetherian
  have hComapStrict : ∀ D : T.scheme.IdealSheafData,
      (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj) D).comap h = D.comap h := by
    intro D
    have hg : ((boundaryComponentIdeal T j hj).comap (𝟙 T.scheme)).comap h = ⊤ := by
      rw [Scheme.IdealSheafData.comap_id]; exact htop
    have h2 := comap_strict_transform_of_center_top (𝟙 T.scheme) (boundaryComponentIdeal T j hj) D h hg
    rw [h2, Scheme.IdealSheafData.comap_id]
  have hListEq : identityBlowupBoundary T j hj
      = List.map (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary)
        ++ [exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)] := rfl
  have hR : identityBlowupBoundary T j hj
      = List.map (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) T.boundary
        ++ [exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)] := by
    rw [hListEq, map_comap_id]
  have key : List.map (fun D : T.scheme.IdealSheafData => D.comap h)
        ((List.map (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) T.boundary).eraseIdx j)
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) := by
    rw [← List.eraseIdx_map, ← List.eraseIdx_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun D _ => hComapStrict D)
  rw [hR, identity_pullback_boundary_eq T,
    take_erase_idx_append_singleton
      (List.map (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) T.boundary)
      (exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) j (T.boundary.length - 1)
      (by simpa using hj) (by simp),
    take_erase_idx_of_eq_length_sub_one T.boundary j (T.boundary.length - 1) hj rfl, key]
  exact MonomialInvariant.boundary_equiv_refl _

theorem identity_transform_field_base_change
    (hInduction12 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundaryComponentIdeal T j hj ^ T.mult = T.ideal)
    (hPrincipal4 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hBoundaryRel2 : ResolutionProblem.BoundaryEquiv E' (T.baseChange2 K f).boundary)
    (hIndexLt7 : j < E'.length)
    (hBoundaryPrefix2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hpre : boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
      (boundaryComponentIdeal T j hj).comap (fieldBaseChangeProjection T K f)) :
    identityBlowupTransformIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
      (identityBlowupTransformIdeal T j hj).comap (fieldBaseChangeProjection T K f) := by
  have hex : ∃ B : T.scheme.IdealSheafData, boundaryComponentIdeal T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := hInduction12 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have hCartier2 : isEffectiveCartierIdeal (boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7) := by
    have hb := hPrincipal4 ((T.baseChange2 K f).withBoundary E') hV' j hIndexLt7
    have hc := exceptionalIdeal_isLocallyPrincipal hb
    rwa [exceptional_ideal_eq_comap, Scheme.IdealSheafData.comap_id] at hc
  have key := comap_exceptional_quotient_of_factor (fieldBaseChangeProjection T K f) T.ideal
      (boundaryComponentIdeal T j hj)
      (boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7) T.mult hpre hCartier2 hex
  simp only [identityBlowupTransformIdeal, exceptional_ideal_eq_comap, Scheme.IdealSheafData.comap_id]
  exact key

theorem identity_boundary_field_base_change
    (hBoundedOrderCase : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundaryComponentIdeal T j hj ^ T.mult = T.ideal)
    (hPrincipal4 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hOrderBounded : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv E' (T.baseChange2 K f).boundary)
    (hIndexLt7 : j < E'.length)
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hpre : boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
      (boundaryComponentIdeal T j hj).comap (fieldBaseChangeProjection T K f)) :
    ResolutionProblem.BoundaryEquiv
      (List.take (E'.length - 1)
        ((identityBlowupBoundary ((T.baseChange2 K f).withBoundary E') j hIndexLt7).eraseIdx j))
      (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
        (List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j))) := by
  have hBoundaryMap2 : (T.baseChange2 K f).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap (fieldBaseChangeProjection T K f))
          T.boundary := ResolutionProblem.base_change_boundary T K f
  rw [hBoundaryMap2] at hBoundaryEquiv hTakeEq2
  exact flat_pullback_erased_strict_boundary (fieldBaseChangeProjection T K f) hV.is_noetherian
    hV'.is_noetherian inferInstance
    (boundaryComponentIdeal T j hj) (hPrincipal4 T hV j hj)
    (boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7) hpre
    T.boundary E' hBoundaryEquiv.symm j hj hIndexLt7 hTakeEq2

end BoundaryStepCompatibility

end SchemeGeometry

end
