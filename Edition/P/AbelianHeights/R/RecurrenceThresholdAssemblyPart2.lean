/- Reading edition
Combines a harmonic pairing expansion with three further component results to prove the
recurrence threshold reduction.
-/

import P.AbelianHeights.R.RecurrenceThresholdAssembly
import P.AbelianHeights.T.TensorSeparationFromDualBasis
import P.AbelianHeights.C.CramerSubstitutionIdentityProof
import P.AbelianHeights.H.HarmonicPairingSeriesExpansion

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

theorem recurrenceThresholdReduction_holds : SubstitutionHeightReduction :=
  SubstitutionHeightReduction.recurrence_threshold_reduction2 (fun g M τ c hτ => (harmonic_pairing_expansion g M τ c hτ).1)
    SubstitutionHeightReduction.tensor_separation SubstitutionHeightReduction.tensor_functional_product SubstitutionHeightReduction.cramer_substitution_identity


end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
