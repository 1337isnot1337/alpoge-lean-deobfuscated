import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Coprime.Basic
import RationalAbc.LargeCase

/-!
# Why the finite bound survives increasing both thresholds

The input height must be at least J₀. A polynomial coefficient a must satisfy
Q · log(max(1, |a|)) ≤ J. Raising J₀ or Q therefore restricts the input data.
Once a prime is found, its required vanishing property depends on neither
threshold. This is why we can add two to each threshold in the large case.
-/

namespace RationalAbcReading

noncomputable section

open MvPolynomial

-- Project 11 · P.M56484 · line 13
def integerLogHeight (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

-- Project 11 · P.M59609 · line 121 and P.M35500 · line 11
lemma integerLogHeight_nonneg (x : ℤ) : 0 ≤ integerLogHeight x :=
  Real.log_nonneg (le_max_left _ _)

-- Project 11 · P.M56484 · line 88
def PolynomialBound {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop :=
  F.totalDegree ≤ k ∧ ∀ a, Q * integerLogHeight (F.coeff a) ≤ J

/-- The test in P.M56484, lines 99–101, says every polynomial in a certain
recursively constructed submodule vanishes at a point obtained from z.
We keep that test abstract and expose precisely which input data it sees. -/
abbrev PrimeVanishing :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ],
    (n s k : ℕ) → (z : ι → ℤ) → (ρ : κ → MvPolynomial ι ℤ) → (u : ℕ → φ → MvPolynomial ι ℤ) →
    (g : ℕ → φ → ℕ) → (τ : ι → ℝ) → (γ : ℕ → ℝ) → (p : ℕ) → Fact p.Prime → Prop

/-- P.M56484, lines 90–101, with the last three lines replaced by V.
Select a prime greater than k that avoids the nonzero integer M and passes V. -/
def PrimeSelection (V : PrimeVanishing) (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ]
    (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    J₀ ≤ J → (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, PolynomialBound k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, PolynomialBound k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        integerLogHeight (eval z (u j f)) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (integerLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (hp : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧ V ι κ φ n s k z ρ u g τ γ p hp

-- P.M98778, lines 16–22. The coefficient inequality is the only place Q enters.
theorem primeSelection_mono (V : PrimeVanishing) : FiniteBoundMonotone (PrimeSelection V) := by
  intro ι κ φ _ _ _ n s k J₀ Q J₁ Q₁ hSelect hThreshold hQ
    J z ρ u g τ γ M hJ hPoint hRelations hFactors hNonzero hHeight
  have relax : ∀ {f : MvPolynomial ι ℤ}, PolynomialBound k Q₁ J f → PolynomialBound k Q J f :=
    fun hf => ⟨hf.1, fun a =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (integerLogHeight_nonneg _)).trans (hf.2 a)⟩
  exact hSelect J z ρ u g τ γ M ((Nat.cast_le.2 hThreshold).trans hJ) hPoint
    (fun i => ⟨relax (hRelations i).1, (hRelations i).2⟩)
    (fun j hj => ⟨fun f => ⟨relax ((hFactors j hj).1 f).1, ((hFactors j hj).1 f).2⟩,
      (hFactors j hj).2⟩) hNonzero hHeight

/-- Three inputs remain for a chosen certificate predicate and vanishing test.
Construct certificates, use them with prime selection to bound the radical,
and provide a uniform bound for prime selection. -/
theorem logRadicalAbove_of_prime_selection (V : PrimeVanishing) {cert : Certificate}
    (build : CertificateFromBalance cert) (deduce : LogBoundFromCertificate cert (PrimeSelection V))
    (B : ℕ → ℕ → ℕ → ℕ → ℕ) (hB : UniformFiniteBound (PrimeSelection V) B) :
    ∀ j, 2 ≤ j → LogRadicalAbove j (cutoffAt B j) :=
  logRadicalAbove_of_certificates (C := PrimeSelection V) (primeSelection_mono V) build deduce B hB

end

end RationalAbcReading
