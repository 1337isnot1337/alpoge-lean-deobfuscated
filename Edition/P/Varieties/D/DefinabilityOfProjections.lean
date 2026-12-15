/- Reading edition
Proves that bounded projection data along definable families of filtration data is
expressible by formulas, using the search foundations.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.D.DefinableLinearApproachData

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.C
open Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi

theorem projection_definable : SearchFoundations → ProjectionDefinability := by
  intro o Γ D k hs hN hn _ _ _ _ hT hk hG hy _ p τ hp hτ
  have K := o.toGaloisBasis
  have s := degreeData2.isFormula_exists_bounded_effective_form K o.searchInput o.searchAux o.denominatorInput (sort_fin2 K (isNat_add2 K hs (constants6 1))) hN (isNat_add2 K hn (constants6 1)) hk hT hp hG hy hτ
  refine isFormula_congr s fun z => exists_congr fun e => and_congr_right' (exists_congr fun χ => ⟨fun ⟨a, f, u1, hCoord11, hOptCoord, u4, hImpl, x, t, i, v1, v2, v3, hTail21⟩ =>
    ⟨a none, fun o => a (some o), f, u1, hCoord11, hOptCoord none, fun o => hOptCoord (some o), u4, fun x t h => (hImpl x t h.1 h.2.1 h.2.2).imp_right fun w u => w u.1 u.2, x, t, ⟨v1, v2, v3⟩, i, hTail21⟩,
    fun ⟨a₀, a, f, u1, hCoord11, u0, hOptCoord, u4, hImpl, x, t, v, i, hTail21⟩ => ⟨fun o => o.elim a₀ a, f, u1, hCoord11, Option.forall.2 ⟨u0, hOptCoord⟩, u4,
      fun x t h1 h2 h3 => (hImpl x t ⟨h1, h2, h3⟩).imp_right fun w i j => w (i, j), x, t, i, v.1, v.2.1, v.2.2, hTail21⟩⟩)

end ProjectiveVarieties2.C
