/- Reading edition
Hardness of fine approximation yields a four-point violation, hence a
distinguished flat. Its existence suffices to obtain minimal flat Liouville data.
-/

module

public import P.Auxiliary.A.AdmissibleFlatsDiscretization
public import P.Auxiliary.F.FourPointObstructionApproximation
public import P.Auxiliary.F.FlatValuationHalfSupportFormula

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

theorem hardFineApprox.minimalFlatData_nonempty (h : hardFineApprox) : Nonempty MinimalFlatLiouvilleData :=
  MinimalFlatConstruction.minimalFlatData_nonempty h.violation_of_hardFineApprox.toRealizableByFlat

end AuxiliaryTheory
