/- Reading edition
States that a compatible Frobenius step between lattice data, controlled by a transport
matrix and a triangular correction, preserves congruence of level 3M² and the theta-data
relation.
-/

import P.PureShimura.F.ForwardStepConstructionAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix
def FrobeniusStepPreservesCongruence : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : CoordinateFamily e) b x h k x' h' k' Y,
  P.a ∈ levelCongruenceSet D p 3 → IsFrameFactorization a P x h k → FormAlgebra P P' → Frame2 P' h' b → isParallelTransport a (Ideal.span {(p : e.W)}) x x' Y → isLatticeAutomorphism e.H ⊤ k' →
  isWeightTriangular e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ levelCongruenceSet D p 3 ∧ congruentModAwayFromP (3 * M ^ 2) P.a Q.a ∧ IsFrameFactorization a Q x' h' k'

end PureShimura2.LatticeModel
