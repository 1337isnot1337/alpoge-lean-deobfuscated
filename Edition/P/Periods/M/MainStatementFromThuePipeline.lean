/- Reading edition
Derives the combined main statement on period uniformization and effective theta height
bounds by feeding the integral Thue pipeline result into a general assembly lemma.
-/

import P.Periods.C.CombinedMainStatementAssembly
import P.Periods.W.WeightedTangentHeightCorollaries

namespace PeriodLatticeRealization

theorem main_statement_of_thue_pipeline : CombinedMainStatement := combined_main_statement_of_corollaries integral_thue_of_pipeline

end PeriodLatticeRealization
