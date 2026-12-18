/- Reading edition
Compare the public definitions with their counterparts in the proof library for Effective
Faltings.
-/

import Statements.EffectiveFaltings
import P.AdditionalResults.A.AbelianDifferenceLawPresentations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace FaltingsCosetsBridge

theorem definitions_eq :
    @EffectiveFaltings.AbelianSetting.Algebraic = @_root_.AbelianSetting2.Algebraic2 ∧
    @EffectiveFaltings.AbelianSetting.Ground = @_root_.AbelianSetting2.Ground2 ∧
    @EffectiveFaltings.AbelianSetting.specMap = @_root_.AbelianSetting2.specMap2 ∧
    @EffectiveFaltings.AbelianSetting.value = @_root_.AbelianSetting2.value2 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.Homogeneous = @_root_.ArithmeticResults.LogCotangent2.Homogeneous2 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.coeffHeight = @_root_.ArithmeticResults.LogCotangent2.coeffHeight2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev upAbelianVariety {K : Type} [Field K] (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    _root_.AbelianSetting2.AbelianVariety2 K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev toImportedCharts2 {K : EffectiveFaltings.AbelianSetting.Ground} {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AbelianSetting2.AbelianVariety2.importedCharts (K := K) (upAbelianVariety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev ofImportedAbelianVariety {K : Type} [Field K] (A : _root_.AbelianSetting2.AbelianVariety2 K) :
    EffectiveFaltings.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev ofImportedCharts {K : _root_.AbelianSetting2.Ground2} {A : _root_.AbelianSetting2.AbelianVariety2 K} {m : ℕ}
    (c : A.importedCharts m) : EffectiveFaltings.AbelianSetting.AbelianVariety.Charts (K := K) (ofImportedAbelianVariety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self2, c.inf_eq, c.ratio_mul, c.generate⟩

theorem offCosetsWithIff (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B ↔ _root_.AbelianSetting2.importedOffCosetsWith a B := by
  constructor
  · intro h g K instNumberField A r c
    exact @h g K instNumberField (ofImportedAbelianVariety A) r (ofImportedCharts c)
  · intro h g K instNumberField A r c
    exact @h g K instNumberField (upAbelianVariety A) r (toImportedCharts2 c)

theorem additionLawsExistIff : EffectiveFaltings.AbelianSetting.AdditionLawsExist ↔ _root_.AbelianSetting2.importedAdditionLawsExist := by
  constructor
  · intro h K instNumberField A r c
    exact @h K instNumberField (ofImportedAbelianVariety A) r (ofImportedCharts c)
  · intro h K instNumberField A r c
    exact @h K instNumberField (upAbelianVariety A) r (toImportedCharts2 c)

end FaltingsCosetsBridge

end
