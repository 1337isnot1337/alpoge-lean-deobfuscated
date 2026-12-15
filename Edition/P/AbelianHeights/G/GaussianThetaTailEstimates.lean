/- Reading edition
States tail bounds for polynomially weighted Gaussian lattice sums over reduced positive
matrices, showing nonzero shifted terms decay exponentially in the scaling, and extends
them to linearly twisted exponents.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Real

variable {g : ℕ}

def IsReducedImaginaryPart (c C : ℝ) (Y : Matrix (Fin g) (Fin g) ℝ) : Prop :=
  Y.IsSymm ∧ (∀ i j, |Y i j| ≤ C * min (Y i i) (Y j j)) ∧
    (∀ x : Fin g → ℝ, c * ∑ i, Y i i * x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧ ∀ i, c ≤ Y i i

def shiftedLatticePoint2 (w : Fin g → ℝ) (N : ℝ) (k : Fin g → ℤ) : Fin g → ℝ :=
  fun i => w i + N * k i

def ShiftedQuadFormLowerBound : Prop :=
  ∀ (g : ℕ) (c C R N : ℝ) (Y : Matrix (Fin g) (Fin g) ℝ) (w : Fin g → ℝ) (k : Fin g → ℤ),
    0 < c → 0 ≤ N → IsReducedImaginaryPart c C Y → (∀ i, |w i| ≤ R) →
      N * (N - 2 * g * C * R / c) * ((fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)) ≤
          shiftedLatticePoint2 w N k ⬝ᵥ Y *ᵥ shiftedLatticePoint2 w N k - w ⬝ᵥ Y *ᵥ w ∧
        c ^ 2 * ∑ i, (k i : ℝ) ^ 2 ≤ (fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)

def GaussianLatticeTailBound : Prop :=
  ∀ g d : ℕ, ∃ K : ℝ, ∀ t A : ℝ, 1 ≤ t → 1 ≤ A →
    Summable (fun k : Fin g → ℤ =>
        (A * (1 + ∑ i, |(k i : ℝ)|)) ^ d * exp (-t * ∑ i, (k i : ℝ) ^ 2)) ∧
      ∑' k : Fin g → ℤ, (if k = 0 then 0 else
          (A * (1 + ∑ i, |(k i : ℝ)|)) ^ d * exp (-t * ∑ i, (k i : ℝ) ^ 2)) ≤
        K * A ^ d * exp (-t)

def PolynomialThetaTailBound : Prop :=
  ∀ (g d : ℕ) (c C R : ℝ), 0 < c → ∃ N₀ K κ : ℝ, 0 < κ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ (Y : Matrix (Fin g) (Fin g) ℝ), IsReducedImaginaryPart c C Y → ∀ w : Fin g → ℝ, (∀ i, |w i| ≤ R) →
      ∀ P : MvPolynomial (Fin g) ℂ, P.totalDegree ≤ d →
        Summable (fun k : Fin g → ℤ =>
            ‖MvPolynomial.eval (fun i => (shiftedLatticePoint2 w N k i : ℂ)) P‖ *
              exp (-π * (shiftedLatticePoint2 w N k ⬝ᵥ Y *ᵥ shiftedLatticePoint2 w N k))) ∧
          ∑' k : Fin g → ℤ, (if k = 0 then 0 else
              ‖MvPolynomial.eval (fun i => (shiftedLatticePoint2 w N k i : ℂ)) P‖ *
                exp (-π * (shiftedLatticePoint2 w N k ⬝ᵥ Y *ᵥ shiftedLatticePoint2 w N k))) ≤
            K * (∑ m ∈ P.support, ‖P.coeff m‖) * exp (-κ * N) * exp (-π * (w ⬝ᵥ Y *ᵥ w))

def PolynomialTailBoundAssembly : Prop :=
  ShiftedQuadFormLowerBound → GaussianLatticeTailBound → PolynomialThetaTailBound

def TwistedThetaTailBound : Prop :=
  ∀ (g d : ℕ) (c C R : ℝ), 0 < c → ∃ N₀ K κ : ℝ, 0 < κ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ (Y : Matrix (Fin g) (Fin g) ℝ), IsReducedImaginaryPart c C Y → ∀ u y : Fin g → ℝ,
      (∀ i, |u i| ≤ R) → (∀ i, |(Y⁻¹ *ᵥ y) i| ≤ R) →
      ∀ P : MvPolynomial (Fin g) ℂ, P.totalDegree ≤ d →
        Summable (fun k : Fin g → ℤ =>
            ‖MvPolynomial.eval (fun i => (shiftedLatticePoint2 u N k i : ℂ)) P‖ *
              exp (-π * (shiftedLatticePoint2 u N k ⬝ᵥ Y *ᵥ shiftedLatticePoint2 u N k) -
                2 * π * (shiftedLatticePoint2 u N k ⬝ᵥ y))) ∧
          ∑' k : Fin g → ℤ, (if k = 0 then 0 else
              ‖MvPolynomial.eval (fun i => (shiftedLatticePoint2 u N k i : ℂ)) P‖ *
                exp (-π * (shiftedLatticePoint2 u N k ⬝ᵥ Y *ᵥ shiftedLatticePoint2 u N k) -
                  2 * π * (shiftedLatticePoint2 u N k ⬝ᵥ y))) ≤
            K * (∑ m ∈ P.support, ‖P.coeff m‖) * exp (-κ * N) *
              exp (-π * (u ⬝ᵥ Y *ᵥ u) - 2 * π * (u ⬝ᵥ y))

def TwistedTailFromUntwisted : Prop := PolynomialThetaTailBound → TwistedThetaTailBound

end ArithmeticCore.AbelianHeights2
