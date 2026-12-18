/- Reading edition
Defines IsProjectiveTripleExtension for pairwise opposition and {0, 1, ∞}
supportFiberLimit reconstruction at embedded OnePoint (ZMod p) points. Also defines
cancelsOnTriple on {0, 1, ∞} pairs and atomless marginalMeasure at those points.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportD
public import P.PrimeCoordinates.S.SupportFiberLimitAdditivity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

open Classical in
structure IsProjectiveTripleExtension (L : OnePoint K → UnitFiltration M) : Prop where
  pairwise_opposite : ∀ s s', s ≠ s' → Filtration2.IsOpposite (L (embed2 p s)) (L (embed2 p s'))
  supportFiberLimit_eq : ∀ s, supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K),
      OnePoint.infty} L (embed2 p s) = L (embed2 p s)
def cancelsOnTriple (L : OnePoint K → UnitFiltration M) (y : UnitFiltration M) : Prop :=
  Filtration2.CancelsOnSteps (L (0 : K)) (L (1 : K)) y ∧ Filtration2.CancelsOnSteps (L (0 : K)) (L OnePoint.infty) y ∧
    Filtration2.CancelsOnSteps (L (1 : K)) (L OnePoint.infty) y
def hasAtomlessProjectiveLaws (L : OnePoint K → UnitFiltration M) : Prop := ∀ s a, (L (embed2 p s)).marginalMeasure {a} = 0
end AuxiliaryTheory.PrimeCoordinates
