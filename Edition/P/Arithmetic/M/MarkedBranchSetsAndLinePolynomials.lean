/- Reading edition
Defines finite sets with two distinct marked elements, their admissibility predicate and
associated polynomial, and proves compatibility with coefficient maps and conditional
existence.
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

noncomputable section

open Polynomial

namespace ArithmeticCore.FrobeniusProjectiveFiltration

abbrev IndexQuadruple (ι : Type) : Type := ι × ι × ι × ι

abbrev MarkedBranchSet (ι : Type) : Type := {v : Finset ι × ι × ι // v.2.1 ≠ v.2.2 ∧ v.2.1 ∈ v.1 ∧ v.2.2 ∈ v.1}

variable {ι : Type} [DecidableEq ι]

abbrev IsAdmissibleMarkedSet (Q : Set (IndexQuadruple ι)) (v : MarkedBranchSet ι) : Prop := FilteredChartTree.GaussianRayAgreement Q v.1.1 v.1.2.1 v.1.2.2

abbrev markedSetPolynomial [Fintype ι] {R : Type} [CommRing R] (r : IndexQuadruple ι → R) (v : MarkedBranchSet ι) : R[X] :=
  FilteredChartTree.factorProduct2 r v.1.1 v.1.2.1 v.1.2.2

theorem map_markedSetPolynomial [Fintype ι] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : IndexQuadruple ι → R) (v : MarkedBranchSet ι) : markedSetPolynomial (fun q => f (r q)) v = (markedSetPolynomial r v).map f := by
  simp only [markedSetPolynomial, FilteredChartTree.factorProduct2, FilteredChartTree.chartFactor, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem exists_admissible_marked_set {Q : Set (IndexQuadruple ι)} {A : Finset ι} {i : ι} (h : FilteredChartTree.ShiftChainCondition Q A i) (hA : 2 ≤ A.card) :
    ∃ v, IsAdmissibleMarkedSet Q v := by
  cases h with
  | leaf => simp at hA
  | node _ _ _ hc _ _ _ => exact ⟨⟨(_, _, _), hc.1, hc.2.1, hc.2.2.1⟩, hc⟩

structure ChartTreeHypotheses : Prop where
  fieldCase : FilteredChartTree.chartTreeResidueSumBound
  partCase : FilteredChartTree.wittLogDerivFactorization
  injCase : FilteredChartTree.nonarchimedeanChartTree
  injEval : FilteredChartTree.chartTreeCardAddOne
  diffCase : FilteredChartTree.boundedIntegerRescaling
  heightCase : FilteredChartTree.placeScalingMultipleExists
  depthCase : FilteredChartTree.integerPowerApproximationBounds

end ArithmeticCore.FrobeniusProjectiveFiltration
