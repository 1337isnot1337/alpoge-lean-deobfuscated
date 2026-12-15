/- Reading edition
Defines compatibility conditions for families of filtrations indexed by projective points.
These cover pairwise opposition, stability under support-fiber limits, cancellation at
three base points and vanishing at single values.
-/

module

public import P.Analytic.S.SingleModuleReexportD
public import P.PrimeCoordinates.S.SupportFiberLimitReparametrization

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

open Classical in
structure IsProjectiveTripleExtension (L : OnePoint K → TriBits M) : Prop where
  of_equiv2 : ∀ s s', s ≠ s' → Filtration2.IsOpposite (L (embed2 p s)) (L (embed2 p s'))
  hPreservesExtremal2 : ∀ s, supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L
    (embed2 p s) = L (embed2 p s)
def cancelsOnTriple (L : OnePoint K → TriBits M) (y : TriBits M) : Prop :=
  Filtration2.CancelsOnSteps (L (0 : K)) (L (1 : K)) y ∧ Filtration2.CancelsOnSteps (L (0 : K)) (L OnePoint.infty) y ∧
    Filtration2.CancelsOnSteps (L (1 : K)) (L OnePoint.infty) y
def hasAtomlessProjectiveLaws (L : OnePoint K → TriBits M) : Prop := ∀ s a, (L (embed2 p s)).extendedGroupLaw {a} = 0
end AuxiliaryTheory.PrimeCoordinates
