/- Reading edition
Extends a vector filtration system satisfying an additional hypothesis to an equivariant
pair and provides compatible affine images of pairs satisfying its defect bound.
-/

module

public import P.PrimeCoordinates.C.ConjugationLimitExtensionsPart2
import P.PrimeCoordinates.E.EquivariantDualFiltrationUltralimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantFiltrationPair
theorem VectorFiltrationSystem.exists_extension_of_support_point (O : AdmissibleData K (finitaryGL p)) (Q : VectorFiltrationSystem O.a) (hQ : Q.AvoidsZeroDirection) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (P : EquivariantFiltrationPair O'.a),
      (∀ v ≠ 0, P.F v = d.toFiltration3 (Q.F v)) ∧
      ∀ G : EquivariantFiltrationPair O.a, Q.HasDefectBound G → ∃ G' : EquivariantFiltrationPair O'.a, d.AffineCompatible G G' ∧ Compatible3 G' P :=
  Top.exists_extension_of_support_point O Q hQ
end AuxiliaryTheory.PrimeCoordinates
