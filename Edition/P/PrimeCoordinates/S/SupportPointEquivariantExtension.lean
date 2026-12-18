/- Reading edition
Extends a system Q satisfying NonposPairingOfSwapFixed to an equivariant pair P matching Q
on nonzero vectors after transport. Each compatible pair lifts to one compatible with P.
-/

module

public import P.PrimeCoordinates.C.ConjugationLimitExtensions
import P.PrimeCoordinates.U.UltralimitEquivariantFiltrationPairs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantFiltrationPair
theorem VectorFiltrationSystem.exists_filtrationPair_extension (O : AdmissibleData K (finitaryGL p)) (Q :
    VectorFiltrationSystem O.a) (hQ : Q.NonposPairingOfSwapFixed) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (P : EquivariantFiltrationPair O'.a),
        (∀ v ≠ 0, P.F v = d.toFiltration3 (Q.F v)) ∧
      ∀ G : EquivariantFiltrationPair O.a, Q.CompatibleWith G → ∃ G' : EquivariantFiltrationPair O'.a,
          d.MapsBasePair G G' ∧ Compatible3 G' P :=
  Top.exists_filtrationPair_extension O Q hQ

end AuxiliaryTheory.PrimeCoordinates
