/- Reading edition
Derives the formal power series curve lifting statement from a hypothesis supplying
bounded fiber witnesses, unpacking the uniform constant and handling each sufficiently
large prime separately.
-/

import P.PureShimura.U.UnipotentExponentialAdicLifting
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.P.PadicExpansionStatementInterfaces
import P.PureShimura.L.LargePrimeNormalizationBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PowerSeries
namespace unitMonomialSupport
variable {n l : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A : Type} [CommRing A] {Z : Vec2 n A}
end unitMonomialSupport
theorem formal_curve_lift_of_fiber_witnesses (hBoundedFibers2 : boundedFiberWitnesses) : formalCurveLiftStmt := fun s => by
  obtain ⟨c, c0, g⟩ := normalized_inputs_for_large_primes s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨witness, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact unitMonomialSupport.exists_adic_powerSeries_lift e.toTaggedSlotIndex e.v.hp.1 witness (hBoundedFibers2.2 p e).2.2.1 g
end PureShimura2.TangentSymplecticCorrespondence
