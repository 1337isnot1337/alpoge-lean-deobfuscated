/- Reading edition
Produces full pair witnesses from the direction hypotheses by applying an arithmetic
action lemma to open convex Euclidean balls.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DiscriminantComplementConnectivity

namespace ProjectiveVarieties2

theorem full_pair_witness_ball : DirectionsIncluded → IrreducibilityStatement := fun _ _ w r Δ => DiscriminantComplement.isPreconnected_compl_zero_locus Metric.isOpen_ball (convex_ball w r) Δ

end ProjectiveVarieties2
