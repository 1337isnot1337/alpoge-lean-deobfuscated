/- Reading edition
Defines auxiliary degree and order parameters and weighted, homogeneous and Mordell
constants derived from them; the graph relation `X 2 - Φ(X 0, X 1)`, signed coordinate
polynomials and the graph point; and, as `Prop` statements only with no proofs, auxiliary
nonvanishing at the Witt lift of the graph point, existence of the auxiliary construction,
parameter constraints and their achievability, and implications from that construction, with
prime selection, to a weighted value bound and onward to homogeneous, Dyson, Mordell and
cubic root and Mahler bounds, with the corresponding constant transfers.
-/

import P.Arithmetic.N.NumberFieldVanishingTransferBounds
import P.Roth.W.WeightedHomogeneousValueBounds
import P.Roth.C.CubicMahlerMeasureApproximation

section

namespace ArithmeticCore.WeightedFormValues

def auxiliaryDegreeParameter (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def auxiliaryOrderParameter (δ n : ℕ) : ℕ := (δ + auxiliaryDegreeParameter δ n + 2) ^ 8
def weightedConstantC0FromBound (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (auxiliaryOrderParameter δ n) + 1
def weightedConstantC1FromBound (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (auxiliaryOrderParameter δ n) + 1
def homogeneousConstantC0FromWeighted (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def homogeneousConstantC1FromWeighted (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def mordellThresholdFromWeighted (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end ArithmeticCore.WeightedFormValues

noncomputable section
namespace ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def graphRelationPoly (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def signedCoordinatePoly (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def graphPoint (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, evalBinaryPoly Φ x y]

def AuxiliaryNonvanishingAtGraphPoint (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) 2 k (fun j => aeval (wittVariables p (fun _ : Fin 3 => 2) (PrimeCoordinates.PrimeFieldClosure p)) (graphRelationPoly Φ j)) τ
      (fun _ => γ) (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (signedCoordinatePoly i σ j f)) ^ K) 1,
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 3 => 2) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (graphPoint Φ x y)) F ≠ 0

def AuxiliaryConstructionExists (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, WeightedFormHypotheses a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ k * (1 + Real.log (binaryPolyCoeffL1Norm Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → evalBinaryPoly Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * evalBinaryPoly Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → AuxiliaryNonvanishingAtGraphPoint p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def AuxiliaryParameterConstraints (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (weightedDysonLoss a b δ + 1 / ((n : ℝ) + 1))

def AuxiliaryParametersAchievable : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - weightedDysonLoss a b δ →
    ∃ (K : ℕ) (e μ : ℝ), AuxiliaryParameterConstraints a b δ n (auxiliaryOrderParameter δ n) K e μ ∧ AuxiliaryConstructionExists a b δ (auxiliaryOrderParameter δ n) K e μ

def AuxiliaryConstructionImpliesWeightedBound : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → AuxiliaryParameterConstraints a b δ n k K e μ →
    AuxiliaryConstructionExists a b δ k K e μ → PrimeSelectionVanishing (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, WeightedFormHypotheses a b δ Φ → WeightedValueLowerBound a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def WeightedBoundImpliesHomogeneousBound : Prop := EffectiveWeightedValueBound → EffectiveHomogeneousFormValueBound
def HomogeneousBoundImpliesDyson : Prop := EffectiveHomogeneousFormValueBound → EffectiveDysonApproximation
def WeightedBoundImpliesMordellBound : Prop := EffectiveWeightedValueBound → EffectiveMordellDifferenceBound
def CubicSyzygyImpliesRootApproximation : Prop :=
  ∀ β heightBound : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → CubicSyzygyValueBound β heightBound → CubicRootApproximationBound β heightBound ∧ CubicRootApproximationMahlerBound β heightBound
def WeightedConstantsGiveHomogeneousConstants : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, WeightedValueBoundWithConstants C0 C1 → FormAndDysonBoundsWithConstants (homogeneousConstantC0FromWeighted C0) (homogeneousConstantC1FromWeighted C1)
def WeightedConstantsGiveMordellThresholds : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, WeightedValueBoundWithConstants C0 C1 → MordellDifferenceBoundWithThresholds (mordellThresholdFromWeighted C0 C1)

end ArithmeticCore.WeightedFormValues
