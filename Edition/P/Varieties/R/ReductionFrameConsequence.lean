/- Reading edition
Combines the directions bundle, uniform bound inputs and local frame statement with a
saturated-ideal model construction to derive a further reduction consequence for
homogeneous generator families.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.T.TangentDimensionAndTranscendenceBases

set_option autoImplicit false

namespace ProjectiveVarieties2

theorem reduction_frame_consequence : DirectionsIncluded → UniformBoundInputs → LocalChartUnitExists → ExistsGenericFrame := fun o _ _ N n d a b E J _ _ _ G hG hM => by
  obtain ⟨R, _, _, l, x, hl, ht, hS⟩ := TangentDimension.exists_generic_point_chart o.sat (gen G) hM
  obtain ⟨e, γ, hγ⟩ := hM.canonical
  have hγ' := ((o.sat N E (gen G)).2.2.2.2.2.1 n a b e γ).1 hγ
  obtain ⟨S, hb⟩ := TangentDimension.exists_transcendenceBasis_coords (n := n) o.sat o.gen o.latticeInput o.derive x l hl G hG hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ'.2 R _ x hx.1 hx.2
    exact ⟨w, h1, h2⟩
  obtain ⟨D, hD⟩ := (o.latticeInput E R).2.1 n _ hb.1
  refine ⟨R, inferInstance, inferInstance, l, S, x, D, ⟨fun h => ?_, hS⟩, hl, ht, ?_, hb, hD⟩
  · simpa [hl] using congrFun h l
  · rw [← ht]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range x)

end ProjectiveVarieties2
