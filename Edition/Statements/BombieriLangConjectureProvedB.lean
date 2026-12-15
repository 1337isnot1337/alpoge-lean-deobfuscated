/- Reading edition
The proof transfers the generated Lang–Vojta finiteness result between two equivalent
representations of a model by preserving its coordinates and generation property. It then
combines this result with finiteness of rational points on the stated hyperbolic
projective loci.
-/

import Statements.BombieriLangConjecture
import P.Hyperbolicity.H.HyperbolicProofInputAssembly

namespace BombieriLang2

theorem definitions_eq :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.ArithmeticCore.V.SchemeSetting2.wedgeD2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.ArithmeticCore.V.SchemeSetting2.PluriForm2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.ArithmeticCore.V.SchemeSetting2.HasTrdeg2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.ArithmeticCore.V.SchemeSetting2.IndependentRatios2 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.ArithmeticCore.Hyperbolic2.Log2.OffBoundary2 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.ArithmeticCore.Hyperbolic2.Log2.IsLogOn2 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.ArithmeticCore.Hyperbolic2.Log2.IsLogGeneralType2 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite = @_root_.ArithmeticCore.Hyperbolic2.HyperbolicFinite2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toImportedProjVariety2 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K) :
    _root_.ArithmeticCore.V.SchemeSetting2.ImportedModel k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  auxProof := Y.adjoin_x

def ofImportedProjVariety {k K : Type} [Field k] [Field K] [Algebra k K] (Y : _root_.ArithmeticCore.V.SchemeSetting2.ImportedModel k K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.auxProof

theorem inverse {k K : Type} [Field k] [Field K] [Algebra k K] :
    (∀ Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K, ofImportedProjVariety (toImportedProjVariety2 Y) = Y) ∧
      ∀ Y : _root_.ArithmeticCore.V.SchemeSetting2.ImportedModel k K, toImportedProjVariety2 (ofImportedProjVariety Y) = Y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem generatedFinitenessIffImported : BombieriLangConjecture.Arithmetic.Hyperbolic.Log.LangVojtaGenerated ↔ _root_.ArithmeticCore.Hyperbolic2.Log2.importedLangVojtaGenerated :=
  ⟨fun h k K _ _ _ _ Y => h k K (ofImportedProjVariety Y), fun h k K _ _ _ _ Y => h k K (toImportedProjVariety2 Y)⟩

theorem iff : BombieriLangConjecture.LangVojtaFiniteness ↔
    ((type_of% @ArithmeticCore.Hyperbolic2.Log2.generatedLangVojtaFinitenessProof) ∧ (type_of% @ArithmeticCore.Hyperbolic2.hyperbolicFinitenessProof)) :=
  and_congr generatedFinitenessIffImported Iff.rfl

theorem published_result : BombieriLangConjecture.LangVojtaFiniteness :=
  iff.2 ⟨ArithmeticCore.Hyperbolic2.Log2.generatedLangVojtaFinitenessProof, ArithmeticCore.Hyperbolic2.hyperbolicFinitenessProof⟩

end BombieriLang2
