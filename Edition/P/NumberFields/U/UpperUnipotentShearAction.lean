/- Reading edition
Defines the upper triangular unipotent matrix with parameter s and maps an indexed
subobject through its induced transformation.
-/

import P.NumberFields.R.RelativeHeightAndFiberEstimateStatements
import P.Auxiliary.G.GraphPreimageDegreeEstimates
import P.Auxiliary.I.IntegralJetMatricesAndFiltrationDegrees

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

def shearMatrix4 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def shearedSections {A : LocalExpansionData} {k : ℕ} (E : A.B.IntegralSupportData k) (s : A.CoordPolynomial) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.product_le_sections e).map (toFieldMatrix (symPowMatrix (shearMatrix4 s) e))

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
