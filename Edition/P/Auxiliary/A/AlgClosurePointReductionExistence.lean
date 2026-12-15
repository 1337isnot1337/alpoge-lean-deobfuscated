/- Reading edition
Proves that every local prime component of a full limit model admits a point reduction
over the algebraic closure of the prime field ZMod P.
-/

module
public import P.Auxiliary.F.FrobeniusPointReductionDataPart2
import P.Auxiliary.M.ModPrimePointReductionExistence
import P.Auxiliary.F.FrobeniusReductionBaseChange

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem Full2.Local2.frobeniusPointReduction_nonempty {Z : Full2} (P : Nat.Primes) (D : Z.Local2 P) :
    Nonempty (FrobeniusPointReduction Z.toEquivariantModel2 D.placeEmbedding (algClosureZMod P)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r⟩ := D.exists_mod_prime_reduction
  exact r.reduction_baseChange

end AuxiliaryTheory
