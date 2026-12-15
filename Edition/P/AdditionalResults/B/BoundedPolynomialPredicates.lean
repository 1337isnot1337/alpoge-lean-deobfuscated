/- Reading edition
Defines complexity-bounded polynomials over algebraic numbers, ideals generated in bounded
degree, bounded rational expressions, and equivalence of points agreeing on vanishing of
bounded polynomials.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.A.AckermannPeriodicityBound
import P.AdditionalResults.A.AckermannGrowthHierarchy
import P.AdditionalResults.D.DerivationTowerData
import P.AdditionalResults.T.ThreeModuleDependencyBundle
import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits
import P.AdditionalResults.C.ConeDerivationsAndValuationBounds
import P.AdditionalResults.P.PolynomialTaylorBoundsAndJacobianCovers
import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField BoundContext ArithmeticBackground BoundConditions EffectiveAlgebra.Vojta
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace ImportedFramework

def productCoeff {σ : Type} (g : ℕ) (P : MvPolynomial σ Qbar) : Prop := P.totalDegree ≤ g ∧ ∀ m, IsExceptionalNumber g (P.coeff m)
def KernelConsequences {σ : Type} (g : ℕ) (I : Ideal (MvPolynomial σ Qbar)) : Prop := I = Ideal.span {P ∈ I | productCoeff g P}
def degreeGenerated {σ k : Type} [Field k] (g : ℕ) (I : Ideal (MvPolynomial σ k)) : Prop := I = Ideal.span {P ∈ I | P.totalDegree ≤ g}
def BoundedDegreeAlgebraic {Ω τ : Type} [Field Ω] [Algebra Qbar Ω] (y : τ → Ω) (g : ℕ) (a : Ω) : Prop :=
  ∃ P : MvPolynomial (Option τ) Qbar, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
section
variable {σ K K' : Type} [Field K] [Algebra Qbar K] [Field K'] [Algebra Qbar K'] (g : ℕ)
def BoundedDefectTuple [Fintype σ] (a : σ → K) : Prop := card σ ≤ g ∧ KernelConsequences g (defectIdeal Qbar a)
def boundedRationalExpr (w : σ → K) (a : K) : Prop := ∃ p q, productCoeff g p ∧ productCoeff g q ∧ aeval w q ≠ 0 ∧ aeval w q * a = aeval w p
def Condition (z : σ → K) (z' : σ → K') : Prop := ∀ P, productCoeff g P → (aeval z P = 0 ↔ aeval z' P = 0)
def sectionDefect (S : Set (σ → K)) : Prop := ∀ z z', Condition g z z' → z ∈ S → z' ∈ S
def FrameworkConditions (p : Ideal (MvPolynomial σ Qbar)) (z : σ → K) : Prop := p ≤ defectIdeal Qbar z ∧ ∀ P, productCoeff g P → aeval z P = 0 → P ∈ p
end
def indicatorWeight {ι : Type} [Fintype ι] (a : ι → Qbar) : ℝ≥0∞ := ENNReal.ofReal (algebraicTupleLogHeight a)
section
end

end ImportedFramework
