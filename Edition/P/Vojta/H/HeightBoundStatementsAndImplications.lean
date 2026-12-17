/- Reading edition
Defines height comparison, algebraic map height, common denominator, root bound, and
first moment statements over algebraic numbers. It also defines implication statements
between named hypotheses and these conclusions. The field `total_layout_size_le` is used
as a real value, not as a size bound proof. The name `SourceHeightImplication` states no
source condition. The name `RootBoundsOfRationalPlacesAndData` states no rational place
or data condition.
-/

import P.Vojta.H.HeightGapIntegralityCertificates
import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial Module ValuedFunctionFields Coordinates4 BogomolovMiyaokaYauTheory
open BogomolovMiyaokaYauTheory.HasDefinableGraph (valuationToAbsoluteValue)
open scoped Classical

def PairedHeightComparison : Prop := ∀ (σ : Qbar →+* ℂ) (r m n N : ℕ) (y : ℕ → Qbar), HasNonzeroEvenAndOddCoordinates r y → HasBoundedScaledRatios r (σ ∘ y) (m + 1) n N →
  absoluteLogHeight2 (fun i : Fin r => y (2 * i + 1)) ≤ absoluteLogHeight2 (fun i : Fin r => y (2 * i)) +
    ht (fun i : Fin (2 * r) => y i) / (m + 1) + (N + 2).factorial

def ArithmeticHeightBound : Prop := ∀ (P : Type) [HasSize P] (I J : P → Type) [∀ π, Finite (I π)] [∀ π, Finite (J π)]
  (R : ∀ π, (I π ⊕ J π → ℂ) → Prop) (m : P → ℕ), IsAdmissible8 I → IsAdmissible8 J → IsDefinableRelation (fun π => I π ⊕ J π) R → ShiftChainCondition m →
  ∃ C : P → ℝ, ShiftChainCondition C ∧ ∀ π, (∀ (L : Subfield ℂ) (τ : ℂ), FunctionFieldBase L τ → ∀ s ≠ 0, ∀ t ≠ 0, R π (Sum.elim s t) →
    logSupFirstMoment L τ t ≤ logSupFirstMoment L τ s) → ∀ (σ : Qbar →+* ℂ), ∀ s ≠ 0, ∀ t ≠ 0, R π (σ ∘ Sum.elim s t) →
      absoluteLogHeight2 t ≤ absoluteLogHeight2 s + ht (Sum.elim s t) / (m π + 1) + C π

def RootHeightAndDegreeBounds : Prop := ∀ (κ : Type) [Finite κ] (p : MvPolynomial (Option κ) ℤ) (σ : Qbar →+* ℂ) (a : κ → Qbar)
  (y : Qbar) (t : ℂ), aeval (fun o : Option κ => o.elim y a) p = 0 →
  aeval (fun o : Option κ => o.elim t (σ ∘ a)) p ≠ 0 → ht ![y] ≤ (polynomialSize3 p + 1) ^ 2 * (ht a + 1) ∧
    TangentFrame.ForallNumberField fun F _ _ _ => (∀ j, IsInBaseField F (a j)) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ polynomialSize3 p ∧
      Polynomial.aeval y q = 0

def UniformFamilyStatement (p : ∀ (P : Type) [HasSize P] (V κ : P → Type) [∀ π, Finite (κ π)] (_ : ∀ π, κ π → V π),
    (∀ π, (V π → ℂ) → Prop) → Prop) : Prop := ∀ (P : Type) [HasSize P] (V κ : P → Type) [∀ π, Finite (κ π)]
  (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), IsAdmissible8 κ → IsDefinableRelation V R → (∀ π, HasUniformBoxBound (a π) (R π)) → p P V κ a R

def AlgebraicMapHeightBound : Prop := UniformFamilyStatement fun P _ V _ _ a R => ∀ (I : P → Type) [∀ π, Finite (I π)] S, IsAlgebraicFamily V I S →
  ∃ c : P → ℕ, ShiftChainCondition c ∧ ∀ π (σ : Qbar →+* ℂ) (y : V π → Qbar) v, R π (σ ∘ y) →
    ht (S π ⟨Qbar, y, v⟩) ≤ c π * (ht (y ∘ a π) + 1) ∧ TangentFrame.ForallNumberField fun F _ _ _ => (∀ j, IsInBaseField F (y (a π j))) → ∀ i,
      ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (show Qbar from S π ⟨Qbar, y, v⟩ i) q = 0

def CommonDenominatorBound2 : Prop := UniformFamilyStatement fun P _ V _ _ a R => ∀ f, IsRatioOfValuationSuprema V f → ∃ C : P → ℝ, ShiftChainCondition C ∧
  ∀ π (σ : Qbar →+* ℂ) (y : V π → Qbar), R π (σ ∘ y) → TangentFrame.ForallNumberField fun F _ _ _ => (∀ j, IsInBaseField F (y (a π j))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v M * f π ⟨Qbar, y, v⟩ ≤ 1

def LowerBoundOfNonnegativeFirstMoment : Prop := UniformFamilyStatement fun P _ V _ _ a R => ∀ f (ε : P → ℝ), IsLogRatioDefinable V f → (ShiftChainCondition fun π => (ε π)⁻¹) →
  ∃ C : P → ℝ, ShiftChainCondition C ∧ ∀ π, 0 < ε π → (∀ (L : Subfield ℂ) (τ : ℂ), FunctionFieldBase L τ → ∀ x, R π x →
    0 ≤ mean2 fun b : NormalizedPlace L τ => f π ⟨ℂ, x, valuationToAbsoluteValue b.1⟩) → ∀ (σ : Qbar →+* ℂ) (y : V π → Qbar), R π (σ ∘ y) →
      TangentFrame.ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ v, IsInBaseField E (y v)) → CyclicGraphData.HasFinitePlaceSupport T (fun v => f π ⟨Qbar, y, v⟩) ∧
        -(finrank ℚ E * (ε π * ht (y ∘ a π) + C π)) ≤ T.total_layout_size_le fun v => f π ⟨Qbar, y, v⟩

def EvenDominanceImplication : Prop := HasDefinableGraph.PowerDominationOfHeightBounds → HasDefinableGraph.Integral → IntegralityBoundAxioms → evenDominanceDichotomy
def PairedHeightImplication : Prop := TangentFrame.PlaceProperties → CyclicGraphData.ProductFormulaAxioms → IntegralityBoundAxioms → PairedHeightComparison
def SourceHeightImplication : Prop := TangentFrame.PlaceProperties → HasDefinabilityClosure → DefinableLogic → DefinableComplexFunctions → uniformSearchBound → IntegralityBoundAxioms → PairedHeightComparison → ArithmeticHeightBound
def RootBoundsOfRationalPlacesAndData : Prop := TangentFrame.PlaceProperties → CyclicGraphData.ProductFormulaAxioms → RootHeightAndDegreeBounds
def AlgebraicMapImplication : Prop := TangentFrame.PlaceProperties → CyclicGraphData.HeightBoundOfCoordinateBounds → DefinableLogic → DefinableComplexFunctions → AlgebraicDependenceBound2 → RootHeightAndDegreeBounds → AlgebraicMapHeightBound
def CommonDenominatorStep : Prop := TangentFrame.PlaceProperties → HasDefinableGraph.denominatorClearingStatement → AlgebraicClosureRules → AlgebraicMapHeightBound → CommonDenominatorBound2
def FirstMomentLowerBoundReduction : Prop := NormMeanDegreeAxioms → TangentFrame.PlaceProperties → CyclicGraphData.ProductFormulaAxioms → DefinableLogic → DefinableComplexFunctions → AlgebraicClosureRules → ArithmeticHeightBound →
  AlgebraicMapHeightBound → LowerBoundOfNonnegativeFirstMoment

end ArithmeticCore.Vojta
