/- Reading edition
Combines matrix auxiliary polynomial existence, iterated elimination bounds and two
reduction hypotheses to obtain auxiliary polynomial families with the prescribed growth
parameters.
-/

module
public import P.Arithmetic.M.MovingCoordinateReductionStatementsPart2
public import P.Arithmetic.R.RootConstraintReductionConditions

@[expose] public section

namespace ArithmeticCore.Gadget.LocalCertificateExistence

theorem auxiliary_family_exists_of_components2 (hA : MatrixToRootAuxiliaryExistence) (hC : RootAuxiliaryFromConstraintsAndElimination2)
    (hAux75 : ∀ q l : ℕ, MatrixAuxiliaryExistence 2 q (matrixAuxiliaryOffset q) (certificateDepth q l) l)
    (hCert4 : ∀ S N : ℕ, BoundedHomogeneousElimination S N ((fun N : ℕ => (N + 1) * N)^[S] N)) (q : ℕ) :
    auxiliaryPolynomialFamilyExists q (rootAuxiliaryOffset q) (certificateDepth q) (certificateSizeBound q) := fun l =>
  hC q (matrixAuxiliaryOffset q + 2) (certificateDepth q l) l (certificateSizeBound q l) (hA q (matrixAuxiliaryOffset q) (certificateDepth q l) l (hAux75 q l))
    (hCert4 _ _)

end ArithmeticCore.Gadget.LocalCertificateExistence
