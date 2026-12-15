/- Reading edition
Defines scaled Fourier coefficients of theta-polynomial functions on the unit cube and
states that their vanishing forces vanishing, linking this to a polynomial bound on
linearly independent weighted homogeneous polynomials.
-/

module
public import P.AbelianHeights.B.BigradedThetaFunctionDimensionBound
public import P.AbelianHeights.S.SiegelThetaCoordinateRingFramework

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

def scaledFourierCoeff {g : ℕ} (M : ℕ) (f : (Fin g → ℂ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
    f (fun i => (M : ℂ) * x i) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i, (m i : ℂ) * x i)

def thetaPolyFunction (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) : (Fin g → ℂ) → ℂ :=
  fun z => aeval (thetaConstantAndSeries M τ z) G

def thetaPolyFourierCoeffs (M l : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    (Fin g → Fin (l * M ^ 2)) → ℂ :=
  fun a => scaledFourierCoeff M (thetaPolyFunction M τ G) fun i => ((a i : ℕ) : ℤ)

def fourierCoeffsDetermineThetaPoly : Prop :=
  ∀ (g M j l : ℕ) (G : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → 1 ≤ l →
    G.IsWeightedHomogeneous (thetaBidegree g M) (j, l) → sourceSiegel τ →
    thetaPolyFourierCoeffs M l τ G = 0 → thetaPolyFunction M τ G = 0

def weightedDimensionBound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ, 1 ≤ l →
    ∀ s : Finset (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (thetaBidegree g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} => thetaPolyFourierCoeffs M l τ.1 G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def dimensionBoundFromFourier : Prop :=
  WeightedDimensionBound → fourierCoeffsDetermineThetaPoly → weightedDimensionBound → bigradedThetaDimensionBound

end ArithmeticCore.AbelianHeights2
