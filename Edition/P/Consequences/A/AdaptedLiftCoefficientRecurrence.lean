/- Reading edition
Defines the differential expression for adapted lifts and formulates its coefficient
recurrence, polynomial coefficient bounds after clearing denominators, and the
implications connecting these estimates.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates
public import P.Consequences.A.AdaptedLiftCoefficientCriteria

@[expose] public section

namespace ArithmeticResults

open PowerSeries

noncomputable def adaptedLiftResidual {R : Type} [CommRing R] (j₀ : R) (φ : R⟦X⟧) : R⟦X⟧ :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2 * ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)) +
    derivative φ ^ 4 * ((C j₀ + φ) ^ 2 - 1968 * (C j₀ + φ) + 2654208) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2) -
    derivative φ ^ 2 * ((C j₀ + X) ^ 2 - 1968 * (C j₀ + X) + 2654208) *
      ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)

def adaptedLiftRecurrenceFactor (j₀ : ℤ) (N : ℕ) : ℤ :=
  2 * 1728 ^ 2 * ((N : ℤ) - 1) *
    (1728 ^ 2 * (N : ℤ) * ((N : ℤ) - 2) + if j₀ = 0 then 2654208 else 2239488)

def AdaptedLiftCoeffRecurrence : Prop :=
  ∀ (R : Type) [CommRing R] (j₀ : ℤ) (φ : R⟦X⟧) (N : ℕ), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N →
    constantCoeff φ = 0 →
      coeff (N + 1) (adaptedLiftResidual (j₀ : R) φ) =
        (adaptedLiftRecurrenceFactor j₀ N : R) * coeff 1 φ ^ 3 * coeff N φ +
          coeff (N + 1) (adaptedLiftResidual (j₀ : R) (trunc N φ : R⟦X⟧))

def l1Norm3 (Q : Polynomial ℤ) : ℕ := ∑ i ∈ Q.support, (Q.coeff i).natAbs

def HasScaledCoeffBound (H : ℕ) (e : ℤ) (P : Polynomial ℚ) : Prop :=
  ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧
    (l1Norm3 Q : ℚ) ≤ (H : ℚ) ^ (2 * e)

def ScaledCoeffBoundRules : Prop :=
  ∀ H : ℕ, 2 ≤ H →
    (∀ (e e' : ℤ) (P : Polynomial ℚ), e ≤ e' → HasScaledCoeffBound H e P → HasScaledCoeffBound H e' P) ∧
    (∀ e : ℤ, HasScaledCoeffBound H e 0) ∧
    HasScaledCoeffBound H 0 Polynomial.X ∧
    (∀ c : ℤ, c.natAbs ≤ H → HasScaledCoeffBound H 1 (Polynomial.C (c : ℚ))) ∧
    (∀ (e f : ℤ) (P Q : Polynomial ℚ), HasScaledCoeffBound H e P → HasScaledCoeffBound H f Q →
      HasScaledCoeffBound H (e + f) (P * Q)) ∧
    (∀ (e : ℤ) (P Q : Polynomial ℚ), HasScaledCoeffBound H e P → HasScaledCoeffBound H e Q →
      HasScaledCoeffBound H (e + 1) (P + Q)) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), HasScaledCoeffBound H e P → HasScaledCoeffBound H e (-P)) ∧
    (∀ (e : ℤ) (c : ℤ) (P : Polynomial ℚ), c.natAbs ≤ H → HasScaledCoeffBound H e P →
      HasScaledCoeffBound H (e + 1) (Polynomial.C (c : ℚ) * P)) ∧
    (∀ (e : ℤ) (m : ℕ) (L : ℤ) (P : Polynomial ℚ), L ≠ 0 → L ∣ (H : ℤ) ^ m →
      HasScaledCoeffBound H e (Polynomial.C (L : ℚ) * P) → HasScaledCoeffBound H (e + m) P) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), HasScaledCoeffBound H e (Polynomial.X ^ 3 * P) → HasScaledCoeffBound H e P) ∧
    (∀ (A B : (Polynomial ℚ)⟦X⟧) (w w' v : ℕ → ℤ) (M : ℕ), M + 1 ≤ H →
      (∀ i ≤ M, HasScaledCoeffBound H (w i) (coeff i A)) → (∀ j ≤ M, HasScaledCoeffBound H (w' j) (coeff j B)) →
      (∀ i j, i + j ≤ M → w i + w' j ≤ v (i + j)) →
        ∀ k ≤ M, HasScaledCoeffBound H (v k + 1) (coeff k (A * B))) ∧
    (∀ (e E : ℕ) (P : Polynomial ℚ), HasScaledCoeffBound H e P → e ≤ E →
      ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ E) • P ∧
        ∀ i, (Q.coeff i).natAbs ≤ H ^ (E + e))

def TruncatedResidualCoeffBound : Prop :=
  ∀ (H N : ℕ) (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N → 30240 ≤ H →
    N + 2 ≤ H → constantCoeff φ = 0 → coeff 1 φ = Polynomial.X →
    (∀ k, 2 ≤ k → k < N → HasScaledCoeffBound H (100 * ((k : ℤ) - 1) - 50) (coeff k φ)) →
      HasScaledCoeffBound H (100 * ((N : ℤ) - 1) - 60)
        (coeff (N + 1) (adaptedLiftResidual (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)))

def ResidualBoundOfCoeffRules : Prop := ScaledCoeffBoundRules → TruncatedResidualCoeffBound

def AdaptedLiftBoundsOfRecurrence : Prop :=
  AdaptedLiftCoeffRecurrence → ScaledCoeffBoundRules → TruncatedResidualCoeffBound → AdaptedLiftPolynomialSizeBounds

end ArithmeticResults
