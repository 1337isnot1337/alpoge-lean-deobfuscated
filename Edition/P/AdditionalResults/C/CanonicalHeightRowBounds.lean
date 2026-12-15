/- Reading edition
Uses a torsion exactness witness and a three-term estimate for bounded side factorizations
to derive the required row bound.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.D.DoublingSpanRelations
set_option autoImplicit false

theorem CanonicalHeights2.P.row (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (finite_span_of_slot_degree_bounds : CanonicalHeights2.EffectiveHomogeneousNullstellensatz) : CanonicalHeights2.DoublingEvaluationSpanFormula := fun _ _ _ _ _ _ _ _ _ _ _ _ m =>
  m.tor.exact.elim fun L h ν a b hb => CanonicalHeights2.P.ThreeTermBound.exists_scaling_tensor_span_eq slot_degree_growth_bounds finite_span_of_slot_degree_bounds (m.ext L h) m.cut m.le.1 ν a b hb
