/- Reading edition
States two Prop-level inputs, one asserting that elements of a subspace share
characteristic polynomials with centred representatives under every Lie representation,
the other giving a pairing conclusion for primitive ℓ-adic projections.
-/

import P.PureShimura.G.GeometricStabilizerLieReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix
open W (isIrreducibleDatum)
open PureShimura2.Lie (monoElt)
def CentredCharpolyRepresentatives : Prop := ForAllMinimalIdeals fun {n} L K _ I => ∀ subalg, ∀ a ∈ I, ∀ h hPrime7, IsOptimalLieSubalgebra L I subalg a h hPrime7 → ∀ b ∈ subalg, ∃ x ∈ center2 L I a, ∀ (m : ℕ)
  (ρ : Vec2 n K →ₗ[K] SquareMatrix m K), (∀ u v, ρ (monoElt L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def PrimitiveProjectionPairStatement : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime] (ε : SquareMatrix D.n (isPrimrecApproximation l)) subalg, ∀ a ∈ LinearMap.range ε.mulVecLin, ∀ h hPrime7, ∀ y ∈ D.X,
  isIrreducibleDatum D → (¬ ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)) → HasExactLevel D ε → IsOptimalLieSubalgebra D.L (LinearMap.range ε.mulVecLin) subalg a h hPrime7 →
  ContainsNilpotentOrbitImages D y ε subalg → Pair D.L (LinearMap.range ε.mulVecLin) a hPrime7
end PureShimura2.GeometricPointStabilizers
