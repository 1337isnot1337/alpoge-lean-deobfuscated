/- Reading edition
Defines superelliptic solution sets, centered polynomial height coordinates, normalized
reversed translates, auxiliary functions and logarithmic derivatives used in local height
estimates.
-/

module
public import P.Vojta.P.PairHeightConjectureReductionPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame
open Polynomial NumberField Height

section Defs
variable {F : Type} [Field F]

def powerFirstPoints (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.1 ^ N = f.eval p.2}

def nonzeroPowerArguments (N : ℕ) (f : F[X]) : Set F := {t | f.eval t ≠ 0 ∧ ∃ y : F, y ^ N = f.eval t}

def centeredPolynomial (g : F[X]) : F[X] := taylor (-(g.nextCoeff / (g.natDegree : F))) g

def weightedCenteredCoefficients (g : F[X]) : Fin (g.natDegree - 1) → F :=
  fun i => (centeredPolynomial g).coeff (g.natDegree - (i + 2)) ^ (g.natDegree.factorial / (i + 2))

def centeredPolynomialHeight [NumberField F] (g : F[X]) : ℝ := logHeight (weightedCenteredCoefficients g) / (g.natDegree.factorial : ℝ)

def normalizedReverseTranslate (f : F[X]) (t : F) : F[X] := C (f.eval t)⁻¹ * (taylor t f).reverse

def mordell_two_step_corollary [NumberField F] (f : F[X]) (t : F) : ℝ := centeredPolynomialHeight (normalizedReverseTranslate f t)

def frameFunction (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i] f).eval t
  else if i = f.natDegree then t
  else if i = f.natDegree + 1 then t + 1
  else if i = f.natDegree + 2 then 1 + 1 / t
  else 1 + y

def frameLogDerivative (N : ℕ) (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i + 1] f).eval t / (derivative^[i] f).eval t
  else if i = f.natDegree then 1 / t
  else if i = f.natDegree + 1 then 1 / (t + 1)
  else if i = f.natDegree + 2 then -1 / (t * (t + 1))
  else (derivative f).eval t / ((N : F) * y ^ (N - 1) * (1 + y))

def binaryFormTransform (M : ℕ) (γ : Matrix (Fin 2) (Fin 2) F) (f : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (M + 1), C (f.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (M - i)

end Defs

def IsGoodFinitePlace {F : Type} [Field F] [NumberField F] (N : ℕ) (f : F[X]) (w : FinitePlace F) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

def normalizedFactor2 (N M : ℕ) : ℝ := 1 - (M : ℝ) / ((N : ℝ) * ((M : ℝ) - 2))

def ComputableHeightAndCountBounds (𝒟 : Set ℕ) : Prop := ArithmeticCore.V.LogJacobianHeightBound3 𝒟 fun C L => C * (1 + L)

end ArithmeticCore.ReciprocalDifferenceHeights.Frame
