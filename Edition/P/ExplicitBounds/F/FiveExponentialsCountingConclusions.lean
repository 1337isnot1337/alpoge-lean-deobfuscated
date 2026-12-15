/- Reading edition
Applies the established projective input to obtain both the counting statement with the
tower constant and the five exponentials counting statement.
-/

import P.ExplicitBounds.F.FiveExponentialsCountingReductions
import P.ExplicitBounds.P.ProjectiveLevelAndSharpInequalityAssembly

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2

theorem field_counts_six_exponentials : CountingFieldsBounds2.UniformFieldAndTorsionBounds sixfoldTowerBound := all_counts_of_projective_input
    ProjectiveEstimates.LevelBounds.projective_input

theorem field_counts_five_exponentials : FiveLevelFieldAndTorsionBounds := five_counts_of_projective_input ProjectiveEstimates.LevelBounds.projective_input

end ArithBounds.CountingFieldsBounds2.TowerConstants2
