/- Reading edition
Derives total certificate search with effective atlas and height bounds, and an imported
Bombieri–Lang statement, by specializing scheme-setting results to a radical-type counting
function.
-/

import P.Vojta.E.EffectiveAtlasToBombieriLang
import P.Arithmetic.C.ComputableArithmeticHeightEstimates

namespace ArithmeticCore.SchemeSettingConsequences

theorem certificate_search_and_atlas_bounds : ArithmeticCore.V.SchemeSetting2.CertificateSearchTotal ∧ ∀ h, ArithmeticCore.V.SchemeSetting2.EffectiveAtlasAndHeightBounds h :=
  ArithmeticCore.V.SchemeSetting2.effective_atlas_and_height_bounds ArithmeticCore.ComputableHeightEstimates.deriv_le_of_monomial_bound

theorem imported_bombieri_lang : ArithmeticCore.V.SchemeSetting2.ImportedBombieriLang :=
  ArithmeticCore.V.SchemeSetting2.bombieri_lang_of_computable_bounds ArithmeticCore.ComputableHeightEstimates.deriv_le_of_monomial_bound

end ArithmeticCore.SchemeSettingConsequences
