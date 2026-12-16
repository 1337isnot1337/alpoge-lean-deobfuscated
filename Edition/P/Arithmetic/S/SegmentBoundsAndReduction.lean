/- Reading edition
Defines a Busemann discrepancy and geometric bounds, then combines local valuation and
global degree estimates with additional hypotheses to assemble the segment outputs.
-/

import P.Arithmetic.L.LocalArithmeticEstimateStatements

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

def lexKey {A : ArithmeticModel} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).centeredLift x) - pairing2 x.centerByFirstMoment z.centerByFirstMoment

def hTLarge2 : Prop := ∀ (A : ArithmeticModel) (g : finiteRenamingGroup CoordSlot) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  Preliminaries.weightedShiftedRelation A m φ (actOnSub A g U) (actOnSub A g U') = Preliminaries.weightedShiftedRelation A m φ U U'

def BAddLowerBound : Prop := ∀ (A : ArithmeticModel) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).centeredLift x) + pairing2 T.centerByFirstMoment Θ.centerByFirstMoment - norm2 T.centerByFirstMoment * √(2 * lexKey q Θ x) ≤
      (A.pl q).b T ((A.pl q).centeredLift (x ⊞₂ Θ))

def ScaledLexKeyUpperBound : Prop := ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.isFiniteBasic w → A.isFiniteBasic Θ →
  LocalModels.IsIntegerStep w R → LocalModels.IsIntegerStep Θ R → 0 < N →
  lexKey q (m • Θ) (m • w) ≤ m * (A.localBoxDefect q ((N : ℝ≥0) • w) Θ + m * norm2 Θ.centerByFirstMoment ^ 2 / (2 * N))

def LocalRelationBoundOfStepInclusion : Prop := SectionsLeTranslatedSymPowTensor → ValuativeCertificate
def IntervalBoundOfLocalAndGlobalBounds : Prop := TotalLocalDefectLogSumBound → ValuativeCertificate → growthStatement

structure AdmissibleZetaLaws : Prop where
  intervalBound : growthStatement
  t1 : RenamingInvariance3
  t2 : ConstrainedValueMetricBounds
  torsionValues3 : hBetaLe5
  valuationBounds4 : ConstrainedValueSupermodularityBound
  complexSubstBounds2 : IntegerStepCompressionEstimate
  kernelLevelBound2 : relationAxioms
  t8 : hTLarge2
  g1 : BAddLowerBound
  g2 : ScaledLexKeyUpperBound

theorem iterated_reduction_of_segment_bounds (c1 : TotalLocalDefectLogSumBound) (c2 : SectionsLeTranslatedSymPowTensor) (localRelationBound : LocalRelationBoundOfStepInclusion) (intervalBound : IntervalBoundOfLocalAndGlobalBounds) (t1 : RenamingInvariance3) (t2 : ConstrainedValueMetricBounds) (torsionValues3 : hBetaLe5) (valuationBounds4 : ConstrainedValueSupermodularityBound)
    (complexSubstBounds2 : IntegerStepCompressionEstimate) (kernelLevelBound2 : relationAxioms)
    (t8 : hTLarge2) (g1 : BAddLowerBound) (g2 : ScaledLexKeyUpperBound) : AdmissibleZetaLaws :=
  ⟨intervalBound c1 (localRelationBound c2), t1, t2, torsionValues3, valuationBounds4, complexSubstBounds2, kernelLevelBound2, t8, g1, g2⟩

end ArithmeticCore.E.IsAdmissibleZeta
