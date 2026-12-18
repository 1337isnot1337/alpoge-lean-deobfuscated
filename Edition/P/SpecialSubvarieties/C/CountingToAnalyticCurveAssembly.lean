/- Reading edition
Obtains the counting to analytic curve statement by applying an imported reduction to the
previously established tower growth statement.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.SpecialSubvarieties.M.MainTheoremFromGrowthBound

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem countingToAnalyticCurve_holds : CountingToAnalyticCurve := C.main_of_growth_bound towerGrowthStatement_holds

end ZilberPink3.J
