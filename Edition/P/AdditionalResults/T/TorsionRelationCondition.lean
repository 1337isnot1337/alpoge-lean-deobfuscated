/- Reading edition
Exports a previously established relation theorem as the relation condition required in
the torsion point argument.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.AdditionalResults.T.TraceRootsAndSubspaceHeightTransfer

set_option autoImplicit false

theorem TorsionPoints2.P.rel : TorsionPoints2.BoundedSeminormKernelGenerators := TorsionPoints2.P.IsTranslationBound.small_traceZero_subspace
