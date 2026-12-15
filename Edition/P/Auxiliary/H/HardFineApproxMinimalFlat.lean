/- Reading edition
Derives existence of minimal flat Liouville data from the hard fine approximation
hypothesis, by combining it with the imported plane height theorem through flat
realizability.
-/

module

public import P.Auxiliary.A.AdmissibleFlatsDiscretization
public import P.Auxiliary.F.FourPointObstructionApproximation
public import P.Auxiliary.F.FlatValuationHalfSupportFormula

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

theorem hardFineApprox.minimalFlatData_nonempty (h : hardFineApprox) : Nonempty MinimalFlatLiouvilleData :=
  RealizableByFlat.minimalFlatData_nonempty h.violation_of_hardFineApprox.importedPlaneHeightTheorem

end AuxiliaryTheory
