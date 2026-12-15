import Statements.BombieriLangHeights
import P.Arithmetic.L.LogarithmicBoundsFromUniformPoints
import P.Arithmetic.D.DoubleExponentialInputInstances

/-!
The proof transfers seven height bounds from the imported results by identifying the
underlying arithmetic definitions, converting height transfer sites in both directions,
and proving that the two definitions of hyperbolicity modulo a subset agree. It then
combines the four projective and three logarithmic bounds to establish FromEquations.

Source · project-04 · Statements.BombieriLangHeightsProvedA · lines 1–108
-/

namespace ReadingEdition.BombieriLangHeightsAAdapter

open ArithmeticCore.V.Vojta renaming
  Bounded2 → importedBounded,
  Exceptional2 → importedExceptional,
  AlgOfSize2 → importedAlgOfSize,
  Specialises2 → importedSpecialises
open ArithmeticCore.V.SchemeSetting2 renaming
  wedgeD2 → importedWedgeD,
  PluriForm2 → importedPluriForm,
  IsRegularOn2 → importedIsRegularOn,
  HasTrdeg2 → importedHasTrdeg,
  IsDivisorial2 → importedIsDivisorial,
  IndependentRatios2 → importedIndependentRatios,
  IsGeneralType2 → importedIsGeneralType
open ArithmeticCore.HeightTransfer2 (ImportedHeightTransferSite)
open ArithmeticCore.HeightTransfer2 renaming
  count2 → importedHeightTransferCount,
  Data2 → ImportedHeightTransferData
open ArithmeticCore.Hyperbolic2 (ImportedChain importedHyperbolicModulo)
open ArithmeticCore.Hyperbolic2 renaming
  ComplexVec → ImportedHyperbolicSpace,
  NoEntireCurve2 → importedNoEntireCurve
open ArithmeticCore.Hyperbolic2.Log2 renaming
  OffBoundary2 → importedOffBoundary,
  IsLogOn2 → importedIsLogOn,
  IsLogGeneralType2 → importedIsLogGeneralType
open ArithmeticCore.Brody2 renaming
  value2 → importedBrodyValue,
  IsForm2 → importedBrodyIsForm,
  cone2 → importedBrodyCone,
  boundary2 → importedBrodyBoundary
open ArithmeticCore.ProjectiveHeights2 (importedProjectiveLevelWith importedProjectiveLevelBound)
open ArithmeticCore.ProjectiveHeights2 renaming
  zerosAt2 → importedProjectiveZerosAt,
  importedLogarithmicGeneralWith → importedProjectiveGeneralWith,
  importedLogarithmicSpecialWith → importedProjectiveSpecialWith,
  importedLogarithmicHyperbolicWith → importedProjectiveHyperbolicWith,
  importedLogarithmicGeneralBound → importedProjectiveGeneralBound,
  importedLogarithmicSpecialBound → importedProjectiveSpecialBound,
  importedLogarithmicHyperbolicBound → importedProjectiveHyperbolicBound
open ArithmeticCore.HeightTransfer2.ImportedHeightTransferSite renaming
  mk → mkImportedHeightTransferSite
open ArithmeticCore.DoubleExpInput (importedLogarithmicGeneralWith importedLogarithmicSpecialWith)
open ArithmeticCore.DoubleExpInput (importedLogarithmicHyperbolicWith importedLogarithmicGeneralBound)
open ArithmeticCore.DoubleExpInput (importedLogarithmicSpecialBound importedLogarithmicHyperbolicBound)

namespace HeightsFromEquationsProof

-- Definitional equality identifies the arithmetic and geometric predicates used
-- throughout the height bounds.
theorem arithmeticDefinitionsAgree :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @importedBounded ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @importedExceptional ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @importedAlgOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @importedSpecialises ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @importedWedgeD ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @importedPluriForm ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @importedIsRegularOn ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @importedHasTrdeg ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @importedIsDivisorial ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @importedIndependentRatios ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @importedIsGeneralType ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.count = @importedHeightTransferCount ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.Data = @ImportedHeightTransferData ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @ImportedHyperbolicSpace ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve = @importedNoEntireCurve ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary = @importedOffBoundary ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn = @importedIsLogOn ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @importedIsLogGeneralType ∧
    @BombieriLangHeights.Arithmetic.Brody.value = @importedBrodyValue ∧
    @BombieriLangHeights.Arithmetic.Brody.IsForm = @importedBrodyIsForm ∧
    @BombieriLangHeights.Arithmetic.Brody.cone = @importedBrodyCone ∧
    @BombieriLangHeights.Arithmetic.Brody.boundary = @importedBrodyBoundary ∧
    @BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt = @importedProjectiveZerosAt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Reconstructing the imported site field by field preserves all data used in the height
-- transfer argument.
def toImportedSite {M : ℕ} (X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M) : ImportedHeightTransferSite M :=
  @mkImportedHeightTransferSite M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

def fromImportedSite {M : ℕ} (X : ImportedHeightTransferSite M) : BombieriLangHeights.Arithmetic.HeightTransfer.Site M :=
  @BombieriLangHeights.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

-- Both conversions recover the original site by definitional equality.
theorem inverse {M : ℕ} : (∀ X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M, fromImportedSite (toImportedSite X) = X) ∧
    ∀ X : ImportedHeightTransferSite M, toImportedSite (fromImportedSite X) = X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- Induction on chains transports each constructor while preserving the endpoints and
-- length.
theorem chainIff {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ ImportedChain S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

-- The chain equivalence transfers the existence of arbitrarily short chains between the
-- same points.
theorem hyperbolicModuloIff {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ importedHyperbolicModulo S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chainIff S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chainIff S L p q).1 hL.2⟩⟩

-- Converting the universally quantified site allows the level bound to be applied in
-- either formulation.
theorem projectiveLevelWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.LevelWith G ↔ importedProjectiveLevelWith G :=
  ⟨fun h g M r m B e X => h g M r m B e (fromImportedSite X),
    fun h g M r m B e X => h g M r m B e (toImportedSite X)⟩

theorem projectiveGeneralWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.GeneralWith G ↔ importedProjectiveGeneralWith G :=
  ⟨fun h g M X => h g M (fromImportedSite X),
    fun h g M X => h g M (toImportedSite X)⟩

-- In the second alternative the witnessing site must be converted while retaining its
-- properties.
theorem projectiveSpecialWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.SpecialWith G ↔ importedProjectiveSpecialWith G :=
  ⟨fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨toImportedSite X, hX⟩,
    fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨fromImportedSite X, hX⟩⟩

-- Only the second alternative requires translating the hyperbolicity hypothesis.
theorem projectiveHyperbolicWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.HyperbolicWith G ↔ importedProjectiveHyperbolicWith G :=
  ⟨fun h g M E hM hE F _ _ σ θ hθ y hy hHyperbolicAlternative => h g M E hM hE F σ θ hθ y hy (hHyperbolicAlternative.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (hyperbolicModuloIff _ _).2 h3⟩),
    fun h g M E hM hE F _ _ σ θ hθ y hy hHyperbolicAlternative => h g M E hM hE F σ θ hθ y hy (hHyperbolicAlternative.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (hyperbolicModuloIff _ _).1 h3⟩)⟩

theorem logarithmicGeneralWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.GeneralWith G ↔ importedLogarithmicGeneralWith G :=
  ⟨fun h g M r e B X => h g M r e B (fromImportedSite X),
    fun h g M r e B X => h g M r e B (toImportedSite X)⟩

-- The site conversion preserves the witness and its logarithmic height conditions.
theorem logarithmicSpecialWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.SpecialWith G ↔ importedLogarithmicSpecialWith G :=
  ⟨fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨toImportedSite X, hX⟩,
    fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨fromImportedSite X, hX⟩⟩

-- The hyperbolicity equivalence supplies the hypothesis required by each version of the
-- logarithmic bound.
theorem logarithmicHyperbolicWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.HyperbolicWith G ↔ importedLogarithmicHyperbolicWith G :=
  ⟨fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((hyperbolicModuloIff _ _).2 hm),
    fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((hyperbolicModuloIff _ _).1 hm)⟩

-- Combining the seven equivalences in the order of FromEquations identifies the
-- complete conjunction of imported results.
theorem iff : BombieriLangHeights.FromEquations ↔
    ((type_of% @importedProjectiveLevelBound) ∧
      (type_of% @importedProjectiveGeneralBound) ∧
      (type_of% @importedProjectiveSpecialBound) ∧
      (type_of% @importedProjectiveHyperbolicBound) ∧
      (type_of% @importedLogarithmicGeneralBound) ∧
      (type_of% @importedLogarithmicSpecialBound) ∧
      (type_of% @importedLogarithmicHyperbolicBound)) :=
  and_congr (projectiveLevelWithIff _) (and_congr (projectiveGeneralWithIff _) (and_congr (projectiveSpecialWithIff _) (and_congr (projectiveHyperbolicWithIff _)
    (and_congr (logarithmicGeneralWithIff _) (and_congr (logarithmicSpecialWithIff _) (logarithmicHyperbolicWithIff _))))))

-- The reverse implication converts the seven imported proofs into the public height
-- statement.
theorem proveHeightsFromEquations : BombieriLangHeights.FromEquations :=
  iff.2 ⟨importedProjectiveLevelBound, importedProjectiveGeneralBound, importedProjectiveSpecialBound, importedProjectiveHyperbolicBound, importedLogarithmicGeneralBound, importedLogarithmicSpecialBound, importedLogarithmicHyperbolicBound⟩

end HeightsFromEquationsProof

end ReadingEdition.BombieriLangHeightsAAdapter
