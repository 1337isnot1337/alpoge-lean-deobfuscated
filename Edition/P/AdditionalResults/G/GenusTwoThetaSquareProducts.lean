/- Reading edition
Defines six half-period characteristics in genus two and the corresponding products
θ(a+v)θ(a−v) of theta values for a period matrix.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.T.ThetaFunctionsWithRealCharacteristics

namespace ThetaArithmetic.T

open Complex Matrix Transcendence.K

abbrev PlaneVector := V (Fin 2)

abbrev ComplexMatrix2 := Matrix (Fin 2) (Fin 2) ℂ

def evenCharacteristics : Fin 6 → LayeredIndex (Fin 2) 2 := ![(![1, 0], ![1, 0]), (![1, 0], ![1, 1]), (![0, 1], ![0, 1]),
  (![0, 1], ![1, 1]), (![1, 1], ![1, 0]), (![1, 1], ![0, 1])]

noncomputable def sixPoints (i : Fin 6) : PlaneVector := point2 (evenCharacteristics i)

noncomputable def sq_relation (Ω : ComplexMatrix2) (i : Fin 6) (a : PlaneVector) : ℂ := thetaChar Ω (a + sixPoints i) * thetaChar Ω (a - sixPoints i)

end ThetaArithmetic.T
