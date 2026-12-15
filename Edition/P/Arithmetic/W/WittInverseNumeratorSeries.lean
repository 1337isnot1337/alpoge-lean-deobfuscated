/- Reading edition
Defines a finite alternating sum of powers of the Teichmüller lift of the initial Witt
coefficient and the remaining Witt vector.
-/

import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates
import P.AdditionalResults.U.UniformNumberFieldAbcStatementsPart3
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import P.Arithmetic.W.WittRuleSystemDimensionGains
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def wittInverseNumerator {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

end ArithmeticCore.UniformSelection.IsSplitGadget
