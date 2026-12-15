/- Reading edition
Defines simultaneous approximation, multiplicative relation, and minimization conditions
on complex tori together with number field height estimates and lower bounds for
polynomial roots.
-/

module
public import P.Roth.L.LinearRecurrenceZeroBoundConstants

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def ArbitrarilyLateTorusReturns : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), IsOnUnitTorus x → ∀ η : ℝ, 0 < η → ∀ M : ℕ,
    ∃ p : ℕ, M ≤ p ∧ 0 < p ∧ ∀ j, ‖x j ^ p - 1‖ < η

def RealPowerSumRadiusRestriction : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ), Function.Injective z → (∀ m, (powerSum e z m).im = 0) →
    ∀ (R : ℝ) (m : ℕ), (modulusLayerSum e z R m).im = 0

def EmbeddingNormSeparation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (a b : K) (h : ℕ), a ≠ 0 → b ≠ 0 →
    scalarHeight a ≤ h → scalarHeight b ≤ h → ‖σ a‖ < ‖σ b‖ →
    ‖σ a‖ ≤ (1 - 1 / (expHeightBound (Module.finrank ℚ K) h : ℝ)) * ‖σ b‖

def SmallHeightImpliesTorsion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
    scalarHeight x < 1 / (degreeConstant (Module.finrank ℚ K) : ℝ) → ∃ m : ℕ, 0 < m ∧ x ^ m = 1

def HeightAbsoluteLogFormula : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : K), y ≠ 0 →
    2 * (Module.finrank ℚ K : ℝ) * scalarHeight y =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)| + ∑ᶠ v : FinitePlace K, |Real.log (v y)|

def BasicScalarHeightBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      scalarHeight (∑ i ∈ S, x i) ≤ ∑ i ∈ S, scalarHeight (x i) + S.card * Real.log 2) ∧
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      scalarHeight (∏ i ∈ S, x i) ≤ ∑ i ∈ S, scalarHeight (x i)) ∧
    (∀ x : K, 0 ≤ scalarHeight x) ∧
    (∀ z : ℤ, scalarHeight (z : K) ≤ Real.log (|(z : ℝ)| + 1)) ∧
    (∀ (τ : K →+* K) (x : K), scalarHeight (τ x) = scalarHeight x) ∧
    ∀ (σ : K →+* ℂ) (x : K), ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * scalarHeight x)

def BoundedTorusParametrization : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℂ), IsOnUnitTorus ν → ∀ (r β : ℕ) (b : Fin r → Fin n → ℤ),
    (∀ i j, |b i j| ≤ β) →
    (∀ c : Fin n → ℤ, monomialEval ν c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)) →
    ∃ (s : ℕ) (B : Fin n → Fin s → ℤ) (y : Fin s → ℂ), s ≤ n ∧ IsOnUnitTorus y ∧
      (∀ j i, |B j i| ≤ factorialPowBound n β) ∧ (∀ j, ν j = monomialEval y (B j)) ∧
      ∀ x : Fin s → ℂ, IsOnUnitTorus x → ∀ c : Fin n → ℤ, monomialEval ν c = 1 →
        monomialEval (fun j => monomialEval x (B j)) c = 1

def QuantitativeTorusApproximation : Prop :=
  ∀ (n : ℕ) (ν z : Fin n → ℂ), IsOnUnitTorus ν → IsOnUnitTorus z →
    (∀ c : Fin n → ℤ, monomialEval ν c = 1 → monomialEval z c = 1) →
    ∀ k κ : ℕ, 0 < k → 0 < κ →
    (∀ c : Fin n → ℤ, (∀ j, |c j| ≤ gridScale2 n k) → monomialEval ν c ≠ 1 →
      1 / (κ : ℝ) ≤ ‖monomialEval ν c - 1‖) →
    ∀ N₀ : ℕ, ∃ q : ℕ, N₀ ≤ q ∧ q < N₀ + pigeonholeBound n k κ ∧
      ∀ j, ‖ν j ^ q - z j‖ < 1 / (k : ℝ)

def PerturbedTorusMinimumConditions : Prop :=
  ∀ (s m : ℕ) (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ),
    (∀ x, IsOnUnitTorus x → (laurentPolyEval c e x).im = 0) → ∀ (D : ℕ) (t : ℝ), 0 < t →
    ∃ x : Fin s → ℂ, IsOnUnitTorus x ∧
      (∀ y, IsOnUnitTorus y → (laurentPolyEval c e x).re + t * cosineSumTest D x ≤
        (laurentPolyEval c e y).re + t * cosineSumTest D y) ∧
      ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
        -(1 / (t * D)) * ∑ i, (e i j : ℂ) * c i * monomialEval x (e i)

def NonzeroPolynomialRootLowerBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (p : Polynomial K) (h : ℕ), p ≠ 0 →
    (∀ i, scalarHeight (p.coeff i) ≤ h) → ∀ y : ℂ, y ≠ 0 → (p.map σ).eval y = 0 →
    1 / (((p.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h)) ≤ ‖y‖

end ArithmeticCore.Roth2.Subspace2
