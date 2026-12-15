/- Reading edition
Combines chart, height one extension and divisorial inputs to prove the divisorial
valuation criterion separating logarithmic determinants.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

theorem divisorial_valuation_criterion2 : LocalMembershipOfHeightOneTests := by
  intro hRecover hMulEq9 hLogHeightDiv L K _ _ _ _ X n b q w hn hX hw
  refine hMulEq9 L K n (X.chart2 b) (hRecover L K X n hn hX b) q w fun p hpq hp => ?_
  obtain ⟨O, hO, hOSpec⟩ := hLogHeightDiv L K n (X.chart2 b) (hRecover L K X n hn hX b) hn p hp
  have h : w ∈ O := hw O p hO.2.1 hpq hOSpec
  rw [← hOSpec]
  exact h

end ArithmeticCore.PluriformRegularity
