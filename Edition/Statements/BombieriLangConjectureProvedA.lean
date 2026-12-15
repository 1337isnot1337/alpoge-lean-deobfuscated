/- Reading edition
The argument identifies the effective and geometric predicates and converts projective
varieties by preserving their homogeneous prime ideals. This transfers both the ordinary
Bombieri–Lang assertion and its quantitative version with the prescribed Ackermann bound.
-/

import Statements.BombieriLangConjecture
import P.Arithmetic.A.AssembledExplicitInequalitiesPart2

namespace BombieriLangProof

theorem definitions_eq :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.ArithmeticCore.V.Vojta.Bounded2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.ArithmeticCore.V.Vojta.Exceptional2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.ArithmeticCore.V.Vojta.AlgOfSize2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.ArithmeticCore.V.Vojta.QuotOfSize2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.ArithmeticCore.V.SchemeSetting2.wedgeD2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.ArithmeticCore.V.SchemeSetting2.PluriForm2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.ArithmeticCore.V.SchemeSetting2.IsRegularOn2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.ArithmeticCore.V.SchemeSetting2.HasTrdeg2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.ArithmeticCore.V.SchemeSetting2.IsDivisorial2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.ArithmeticCore.V.SchemeSetting2.IndependentRatios2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.ArithmeticCore.V.SchemeSetting2.IsGeneralType2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.ArithmeticCore.V.SchemeSetting2.BigDivisorial2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toImportedProjVariety2 {k : Type} [Field k] (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.ArithmeticCore.V.SchemeSetting2.ImportedProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def ofImportedProjVariety {k : Type} [Field k] (V : _root_.ArithmeticCore.V.SchemeSetting2.ImportedProjVariety k) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, ofImportedProjVariety (toImportedProjVariety2 V) = V) ∧
      ∀ V : _root_.ArithmeticCore.V.SchemeSetting2.ImportedProjVariety k, toImportedProjVariety2 (ofImportedProjVariety V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieriLangIffImported : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ↔ _root_.ArithmeticCore.V.SchemeSetting2.ImportedBombieriLang :=
  ⟨fun h k _ _ V => h k (ofImportedProjVariety V), fun h k _ _ V => h k (toImportedProjVariety2 V)⟩

theorem bombieriLangWithIffImported (G : ℕ → ℕ) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G ↔ _root_.ArithmeticCore.V.SchemeSetting2.ImportedBombieriLangWith G :=
  ⟨fun h g k _ _ θ V => h g k θ (ofImportedProjVariety V), fun h g k _ _ θ V => h g k θ (toImportedProjVariety2 V)⟩

theorem iff : BombieriLangConjecture.BombieriLangBound ↔
    ((type_of% @ArithmeticCore.ProofSteps.importedBombieriLangProof) ∧ (type_of% @ArithmeticCore.ProofSteps.importedQuantitativeBombieriLangProof)) :=
  and_congr bombieriLangIffImported (bombieriLangWithIffImported _)

theorem published_result : BombieriLangConjecture.BombieriLangBound :=
  iff.2 ⟨ArithmeticCore.ProofSteps.importedBombieriLangProof, ArithmeticCore.ProofSteps.importedQuantitativeBombieriLangProof⟩

end BombieriLangProof
