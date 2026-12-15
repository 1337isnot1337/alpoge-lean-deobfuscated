/- Reading edition
States that theta data on an admissible form at a level-three point transport along a form
relation and compatible lower-triangular change, producing an equal point congruent to the
original.
-/

import P.PureShimura.F.FrobeniusStepCongruence
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix
def FormTransportPreservesThetaData : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 14)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : CoordinateFamily e) b x h k x' h' k' Y,
  P.a ∈ levelCongruenceSet D p 3 → IsFrameFactorization a P x h k → FormAlgebra P P' → Frame2 P' h' b → isParallelTransport a (Ideal.span {(p : e.W)}) x x' Y → isLatticeAutomorphism e.H ⊤ k' →
  isWeightTriangular e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ levelCongruenceSet D p 3 ∧ congruentModAwayFromP (3 * M ^ 2) P.a Q.a ∧ IsFrameFactorization a Q x' h' k'
end PureShimura2.LatticeModel
