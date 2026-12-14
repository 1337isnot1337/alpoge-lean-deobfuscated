import Statements.ShafarevichVarieties
import P.M78656

/-!
The argument lifts the equivalence of the two smoothness predicates through the
definitions of general, canonically polarised, minimal and rigid varieties. It then
preserves the computable bound and both finite sets of representatives while translating
the hypotheses of the three conclusions.

Source · project-01 · Statements.ShafarevichVarietiesProvedB · lines 1–63
-/

namespace ReadingEdition.ShafarevichVarietiesBAdapter

open w341306 renaming
  subst → importedHypersurfaceSubst
open w341306.w063834 renaming
  v966035 → importedCond
open GT renaming
  v703907 → ImportedRegular,
  w909576 → ImportedGeneralType
open w675311 renaming
  v795985 → ImportedIsSaturated,
  v466447 → importedTangent,
  move → importedMove
open w675311.w785506 renaming
  w199692 → ImportedIsFunctionField,
  v405209 → ImportedBirational
open w675311.w335229 renaming
  v374654 → ImportedSmooth,
  w774226 → ImportedGoodOutside,
  w692003 → ImportedIsGeneral
open w675311.w124916 renaming
  v349236 → ImportedLocal,
  w590309 → ImportedSameModel,
  w363542 → ImportedGenerate,
  w926949 → ImportedIsomorphic,
  w329193 → ImportedIsCanonicallyPolarised,
  w039790 → ImportedIsMinimalSurface,
  w833705 → ImportedIsRigid
open w675311.w403748 renaming
  w755449 → ImportedIsSmooth
open w675311.w300371 renaming
  w206673 → ImportedGeneralCase
open w685619 renaming
  w705080 → importedShafarevichForVarieties

namespace ShafarevichVarietiesProof

-- These definitional equalities identify the geometric constructions and relations used
-- in the finiteness statement.
theorem varietyDefinitions_eq :
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @importedHypersurfaceSubst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @importedCond ∧
    @ShafarevichVarieties.BirationalTypes.Regular = @ImportedRegular ∧
    @ShafarevichVarieties.BirationalTypes.GeneralType = @ImportedGeneralType ∧
    @ShafarevichVarieties.ProjectiveVarieties.IsSaturated = @ImportedIsSaturated ∧
    @ShafarevichVarieties.ProjectiveVarieties.tangent = @importedTangent ∧
    @ShafarevichVarieties.ProjectiveVarieties.move = @importedMove ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.IsFunctionField = @ImportedIsFunctionField ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.Birational = @ImportedBirational ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.Smooth = @ImportedSmooth ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.GoodOutside = @ImportedGoodOutside ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Local = @ImportedLocal ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.SameModel = @ImportedSameModel ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Generate = @ImportedGenerate ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Isomorphic = @ImportedIsomorphic :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem isSmooth_iff_imported {N : ℕ} {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) :
    ShafarevichVarieties.ProjectiveVarieties.SmoothCase.IsSmooth n I ↔ ImportedIsSmooth n I :=
  -- Both smoothness predicates can be reconstructed from the same two component proofs.
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem isGeneral_iff_imported {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.FieldCase.IsGeneral n d I ↔ ImportedIsGeneral n d I :=
  -- Only the smoothness conjunct requires translation in the definition of a general
  -- variety.
  and_congr (isSmooth_iff_imported n I) Iff.rfl

theorem isCanonicallyPolarised_iff_imported {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I ↔ ImportedIsCanonicallyPolarised n d I :=
  -- The saturation and generation requirements agree once the smoothness conjunct is
  -- translated.
  and_congr (isSmooth_iff_imported n I) Iff.rfl

theorem isMinimalSurface_iff_imported {N : ℕ} {K : Type} [Field K] (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I ↔ ImportedIsMinimalSurface d I :=
  -- The minimal surface condition uses the general variety predicate in dimension two.
  and_congr (isGeneral_iff_imported 2 d I) Iff.rfl

theorem isRigid_iff_imported {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I ↔ ImportedIsRigid n d I :=
  -- Translate both alternatives in the rigidity condition while retaining the dimension
  -- constraint.
  or_congr (isCanonicallyPolarised_iff_imported n d I) (and_congr Iff.rfl (isMinimalSurface_iff_imported d I))

theorem generalCase_iff_imported : ShafarevichVarieties.ProjectiveVarieties.GeneralCase.General ↔ ImportedGeneralCase := by
  constructor
  · rintro ⟨G, hG, h⟩
    -- The original computable function and its proof of computability serve unchanged in
    -- the imported formulation.
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    -- Separate the bounded function field presentation from the finite birational and
    -- isomorphism classifications.
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    -- Convert imported hypotheses back to public predicates so that the original
    -- conclusions apply to the same ideals.
    exact ⟨fun I hI => h1 I ((isGeneral_iff_imported n d I).2 hI), ⟨T, hT, fun I hI => h2 I ((isGeneral_iff_imported n d I).2 hI)⟩,
      T', hT', fun I hI => h3 I ((isRigid_iff_imported n d I).2 hI)⟩
  · rintro ⟨G, hG, h⟩
    -- The converse preserves the same computable bound and reverses the predicate
    -- translations.
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    -- Both finite sets and their cardinality bounds remain valid because only the
    -- hypotheses on the classified ideals change.
    exact ⟨fun I hI => h1 I ((isGeneral_iff_imported n d I).1 hI), ⟨T, hT, fun I hI => h2 I ((isGeneral_iff_imported n d I).1 hI)⟩,
      T', hT', fun I hI => h3 I ((isRigid_iff_imported n d I).1 hI)⟩

theorem iff : ShafarevichVarieties.Varieties ↔ (type_of% @importedShafarevichForVarieties) :=
  generalCase_iff_imported

-- Apply the reverse implication to the imported finiteness theorem.
theorem shafarevichForProjectiveVarieties : ShafarevichVarieties.Varieties :=
  iff.2 importedShafarevichForVarieties

end ShafarevichVarietiesProof

end ReadingEdition.ShafarevichVarietiesBAdapter
