/- Reading edition
Combines a dimension formula at level nine with a size bound for grid sets of tower size E
9 R to derive a packaged statement used in later assembly.
-/

import P.SpecialSubvarieties.O.OptimalBoundsFromPointAndSpecialBounds
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework

set_option autoImplicit false

namespace ZilberPink3.G
open MixedShimura2

theorem homogeneousHeight_holds (al : dimensionFormula 9) (sz : ∀ g M r 𝔲 (D : AsympMonotone g r M 𝔲) R, logT 9 g M → layeredSizeAtMost g r M R →
    D.KernelTestBounds (siegelBlockMatrices g r) (GrowthBounds.E 9 R)) : LevelReductionAndKernelBounds := fun g M l =>
  ⟨l.large_level, l.mono (by norm_num) le_rfl, fun r 𝔲 D => ⟨(al g M l r 𝔲 D).1, fun R h => sz g M r 𝔲 D R l h⟩⟩

end ZilberPink3.G
