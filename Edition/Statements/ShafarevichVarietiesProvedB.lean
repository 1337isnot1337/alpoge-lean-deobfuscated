/- Reading edition
The argument lifts the equivalence of the two smoothness predicates through the
definitions of general, canonically polarised, minimal and rigid varieties. It then
preserves the computable bound and both finite sets of representatives while translating
the hypotheses of the three conclusions.
-/

import Statements.ShafarevichVarieties
import P.AdditionalResults.C.CollectedHeightBoundResults

namespace ShafarevichVarietiesTransfer

theorem definitions_eq :
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.SmoothHypersurfaces2.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.SmoothHypersurfaces2.EffectiveCase2.discriminantBound5 ∧
    @ShafarevichVarieties.BirationalTypes.Regular = @_root_.GT.Regular2 ∧
    @ShafarevichVarieties.BirationalTypes.GeneralType = @_root_.GT.GeneralType2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.IsSaturated = @_root_.ProjectiveVarieties2.IsSaturated2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.tangent = @_root_.ProjectiveVarieties2.tangent2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.move = @_root_.ProjectiveVarieties2.move ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.IsFunctionField = @_root_.ProjectiveVarieties2.BirationalCase2.IsHomogeneousGenericPoint ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.Birational = @_root_.ProjectiveVarieties2.BirationalCase2.Birational2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.Smooth = @_root_.ProjectiveVarieties2.FieldCase2.ProjectiveSmoothnessCondition ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.GoodOutside = @_root_.ProjectiveVarieties2.FieldCase2.GoodOutside2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Local = @_root_.ProjectiveVarieties2.GeneralTypeCase2.Local2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.SameModel = @_root_.ProjectiveVarieties2.GeneralTypeCase2.SameModel2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Generate = @_root_.ProjectiveVarieties2.GeneralTypeCase2.HasRegularDerivationBound ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Isomorphic = @_root_.ProjectiveVarieties2.GeneralTypeCase2.AreModelEquivalent :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem isSmooth_iff_imported {N : ℕ} {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) :
    ShafarevichVarieties.ProjectiveVarieties.SmoothCase.IsSmooth n I ↔ _root_.ProjectiveVarieties2.SmoothCase2.ImportedIsSmooth n I :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem general_variety_iff_imported {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.FieldCase.IsGeneral n d I ↔ _root_.ProjectiveVarieties2.FieldCase2.ImportedIsGeneral n d I :=
  and_congr (isSmooth_iff_imported n I) Iff.rfl

theorem canonically_polarised_iff_imported {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I ↔ _root_.ProjectiveVarieties2.GeneralTypeCase2.ImportedIsCanonicallyPolarised n d I :=
  and_congr (isSmooth_iff_imported n I) Iff.rfl

theorem isMinimalSurface_iff_imported {N : ℕ} {K : Type} [Field K] (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I ↔ _root_.ProjectiveVarieties2.GeneralTypeCase2.ImportedIsMinimalSurface d I :=
  and_congr (general_variety_iff_imported 2 d I) Iff.rfl

theorem isRigid_iff_imported {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I ↔ _root_.ProjectiveVarieties2.GeneralTypeCase2.ImportedIsRigid n d I :=
  or_congr (canonically_polarised_iff_imported n d I) (and_congr Iff.rfl (isMinimalSurface_iff_imported d I))

theorem generalCase_iff_imported : ShafarevichVarieties.ProjectiveVarieties.GeneralCase.General ↔ _root_.ProjectiveVarieties2.GeneralCaseStatement.ImportedGeneralCase := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((general_variety_iff_imported n d I).2 hI), ⟨T, hT, fun I hI => h2 I ((general_variety_iff_imported n d I).2 hI)⟩,
      T', hT', fun I hI => h3 I ((isRigid_iff_imported n d I).2 hI)⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((general_variety_iff_imported n d I).1 hI), ⟨T, hT, fun I hI => h2 I ((general_variety_iff_imported n d I).1 hI)⟩,
      T', hT', fun I hI => h3 I ((isRigid_iff_imported n d I).1 hI)⟩

theorem iff : ShafarevichVarieties.Varieties ↔ (type_of% @CollectedHeightResults.importedShafarevichForVarieties) :=
  generalCase_iff_imported

theorem published_result : ShafarevichVarieties.Varieties :=
  iff.2 CollectedHeightResults.importedShafarevichForVarieties

end ShafarevichVarietiesTransfer
