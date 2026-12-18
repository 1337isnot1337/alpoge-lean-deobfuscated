/- Reading edition
Defines the uniform depths, relation families and subspaces, copy embeddings, torus pair,
shear maps, interpolated products of substituted forms, exponent budgets and the auxiliary
generator set for the algebraic step.
-/

import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
import P.CoordinateModels.B.BoundedExponentPrimeFactorGroups
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.Arithmetic.H.HeightBoundEliminationSetup
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError
import P.CoordinateModels.H.HomogeneousFrobeniusLiftInSpan

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

abbrev uniformDepth (r m : ℕ) : ArithmeticCore.HeightElimination.AuxVar2 r → ℕ := fun _ => m + 1

abbrev uniformDepthProd (d r m : ℕ) : ArithmeticCore.HeightElimination.AuxVar2 r × Fin d → ℕ := fun _ => m + 1

section AuxiliaryResults5

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def relationWittTuple : CoordinateFamily p (Fin 7) (CoordPolynomial K (uniformDepth r m)) :=
  fun j => aeval (wittVariables p (uniformDepth r m) K) (ArithmeticCore.HeightElimination.rel r j)

def relationFamilyProd : CoordinateFamily p (Fin 7 × Fin d) (CoordPolynomial K (uniformDepthProd d r m)) :=
  fun x => aeval (fun y => wittVariables p (uniformDepthProd d r m) K (y, x.2)) (ArithmeticCore.HeightElimination.rel r x.1)

def relationSubspace (k : ℕ) : Submodule K (CoordPolynomial K (uniformDepth r m)) :=
  ArithmeticCore.relationSpace p K (m + 1) k (relationWittTuple p K r m)

def relationSubspaceProd (k : ℕ) : Submodule K (CoordPolynomial K (uniformDepthProd d r m)) :=
  ArithmeticCore.relationSpace p K (m + 1) k (relationFamilyProd p K d r m)

def embedCopy (i : Fin d) : CoordPolynomial K (uniformDepth r m) →ₐ[K] CoordPolynomial K (uniformDepthProd d r m) :=
  ev (p := p) K (uniformDepth r m) (fun y => wittVariables p (uniformDepthProd d r m) K (y, i))

def torusPairFamily : CoordinateFamily p (Fin 2) (CoordPolynomial K (uniformDepth r m)) :=
  ![wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * wittVariables p (uniformDepth r m) K
      ArithmeticCore.HeightElimination.AuxVar2.prodA,
    wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * wittVariables p (uniformDepth r m) K
            ArithmeticCore.HeightElimination.AuxVar2.prodB]

def frobeniusVar (y : ArithmeticCore.HeightElimination.AuxVar2 r) : CoordPolynomial K (uniformDepth r m) := wittFrobeniusSubstitution p (uniformDepth r m) K (X y)

end AuxiliaryResults5

section Approximation3

variable (K : Type) [Field K] (d r : ℕ)

def substFormCopy (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d)
    K :=
  aeval ![X (ArithmeticCore.HeightElimination.AuxVar2.a, i), X (ArithmeticCore.HeightElimination.AuxVar2.c, i) - X (ArithmeticCore.HeightElimination.AuxVar2.a, i)] h

def degreeStepExponent (κ : ℕ) (i : Fin d) : ℕ := ArithmeticCore.HeightElimination.degreeStepFactor d κ ((i : ℕ) + 1)

def monomialFactor (κ δ : ℕ) (i : Fin d) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K :=
  X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ δ * X (ArithmeticCore.HeightElimination.AuxVar2.m, i) ^ degreeStepExponent d κ i *
    (∏ i' ∈ Finset.univ.erase i, X (ArithmeticCore.HeightElimination.AuxVar2.c, i')) ^ degreeStepExponent d κ i

def interpolatedProduct (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), substFormCopy K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), monomialFactor K d r κ δ i

def relationCopy (j : Fin 7) (i : Fin d) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (ArithmeticCore.HeightElimination.rel r j))

end Approximation3

def gapExponent (r s l m : ℕ) : ℕ := ArithmeticCore.HeightElimination.baseMultiplicity m * ((r - 1) * l - s * r)

def auxDegreeBound (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s))

def cExponent (d κ δ : ℕ) (i : Fin d) : ℕ :=
  δ + ∑ i' ∈ Finset.univ.erase i, degreeStepExponent d κ i'

def mExponent (d κ : ℕ) (i : Fin d) : ℕ := degreeStepExponent d κ i

section AuxiliaryResults4

def shiftPolyFirst (r : ℕ) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) ℤ :=
  ArithmeticCore.HeightElimination.scale2 r 0 * (ArithmeticCore.HeightElimination.scale2 r 2 * X (ArithmeticCore.HeightElimination.AuxVar2.q 1) + X ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * ArithmeticCore.HeightElimination.scale2 r
      1 * X (ArithmeticCore.HeightElimination.AuxVar2.q 2))

def shiftPolySecond (r : ℕ) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) ℤ :=
  ArithmeticCore.HeightElimination.scale2 r 1 * (ArithmeticCore.HeightElimination.scale2 r 2 * X (ArithmeticCore.HeightElimination.AuxVar2.q 0) - X ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * ArithmeticCore.HeightElimination.scale2
      r 0 * X (ArithmeticCore.HeightElimination.AuxVar2.q 2))

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def shearForward : CoordPolynomial K (uniformDepth r m) →ₐ[K] CoordPolynomial K (uniformDepth r m) :=
  ev (p := p) K (uniformDepth r m) fun y =>
    if y = ArithmeticCore.HeightElimination.AuxVar2.prodA then
      wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodA + aeval (wittVariables p (uniformDepth r m) K)
              (shiftPolyFirst r)
    else if y = ArithmeticCore.HeightElimination.AuxVar2.prodB then
      wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodB + aeval (wittVariables p (uniformDepth r m) K)
              (shiftPolySecond r)
    else wittVariables p (uniformDepth r m) K y

def shearInverse : CoordPolynomial K (uniformDepth r m) →ₐ[K] CoordPolynomial K (uniformDepth r m) :=
  ev (p := p) K (uniformDepth r m) fun y =>
    if y = ArithmeticCore.HeightElimination.AuxVar2.prodA then
      wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodA - aeval (wittVariables p (uniformDepth r m) K)
              (shiftPolyFirst r)
    else if y = ArithmeticCore.HeightElimination.AuxVar2.prodB then
      wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.prodB - aeval (wittVariables p (uniformDepth r m) K)
              (shiftPolySecond r)
    else wittVariables p (uniformDepth r m) K y

end AuxiliaryResults4

def zeroCoordIdx {r m : ℕ} (y : ArithmeticCore.HeightElimination.AuxVar2 r) : CoordIndex (uniformDepth r m) := ⟨(y, 0), Nat.succ_pos
    m⟩

def admissibleMonomial (p r s l m : ℕ) (a : WittMultiIndex (uniformDepth r m)) : Prop :=
  1 ≤ indexWeight p (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ AuxiliaryTheory.CoordinateModels.PrimeFactorGroups.ex r j →
      (AuxiliaryTheory.CoordinateModels.PrimeFactorGroups.ex r j - 1) * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l - (2 * s + 1))) * p ^ m ≤
        a (zeroCoordIdx (ArithmeticCore.HeightElimination.AuxVar2.u v j))

def weightedBudget (r s l m : ℕ) (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) : ℝ :=
  τ ArithmeticCore.HeightElimination.AuxVar2.prodA * ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ) + τ ArithmeticCore.HeightElimination.AuxVar2.prodB *
      ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ) +
    τ ArithmeticCore.HeightElimination.AuxVar2.unitA * ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) + τ ArithmeticCore.HeightElimination.AuxVar2.unitB *
        ((ArithmeticCore.HeightElimination.baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ)

def auxiliaryGenerators (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) :
    Set (CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (uniformDepth r m)) :=
  {Q | Q ∈ (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)
        {frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.excessFactorVar ^ (ArithmeticCore.HeightElimination.baseMultiplicity m * (l - (2 * s + 1)))} ⊔
        relationSubspace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k) *
      weightAtMost p (uniformDepth r m) _ 1 (auxDegreeBound r s l m) ∧
    Q ∈ weightAtMost p (uniformDepth r m) _ 1 (auxDegreeBound r s l m) ∧
    Q ∈ weightAtMost p (uniformDepth r m) _ τ (weightedBudget r s l m τ)}

end ArithBounds.AlgebraicStep
