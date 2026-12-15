/- Reading edition
Extracts growth inequalities for the slot degree function to bound discriminant
expressions and powers by explicit Ackermann function values.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.AdditionalResults.A.AckermannBoundsForHeightExpressions
set_option autoImplicit false

theorem CanonicalHeights2.P.ack_discriminant_bounds_of_growth (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) : CanonicalHeights2.SmallPointNumericalBounds := CanonicalHeights2.P.DiscriminantEstimates2.ackermann_growth_bounds slot_degree_growth_bounds.2.1 slot_degree_growth_bounds.2.2.1 slot_degree_growth_bounds.2.2.2.2.1
