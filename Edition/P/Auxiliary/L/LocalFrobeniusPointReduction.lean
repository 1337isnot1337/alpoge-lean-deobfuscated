/- Reading edition
Shows each local datum at a prime yields a Frobenius point reduction over the algebraic
closure of the corresponding prime field.
-/

module

public import P.Auxiliary.F.FrobeniusPointReductionData
import P.Auxiliary.M.ModularReductionOfPlaceEmbeddings
import P.Auxiliary.B.BaseChangeOfModelReductions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem Full2.Local2.frobeniusPointReduction_nonempty {Z : Full2} (P : Nat.Primes) (D : Z.Local2 P) :
    Nonempty (FrobeniusPointReduction Z.toEquivariantModel2 D.placeEmbedding (algClosureZMod P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.exists_mod_prime_reduction.elim fun r => r.reduction_baseChange (K' := AlgebraicClosure (ZMod P.1))

end AuxiliaryTheory
