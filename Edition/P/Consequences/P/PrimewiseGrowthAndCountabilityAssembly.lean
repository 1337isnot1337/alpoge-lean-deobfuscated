/- Reading edition
Combines two hypotheses concerning growth and countability to establish the paired
conclusions for a Weierstrass curve at each prime.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

public section

namespace ArithmeticResults

open StatementData

theorem combine_growth_and_countability : ReductionCasesImplyTraceBounds := by
  intro hGrowth9 hCountable W p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h => (hGrowth9 W p h).1, fun h => (hCountable W p h).1⟩

end ArithmeticResults
