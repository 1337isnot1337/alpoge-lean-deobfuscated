/- Reading edition
Defines the families of effective height bound statements for unit equations, square and
superelliptic equations, Thue and Thue–Mahler equations, generalized Fermat equations,
elliptic integral points and perfect powers of polynomial values.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences

@[expose] public section

namespace ReciprocalBoundConsequences

open StatementData ArithmeticResults Polynomial

def heightConductorFamily (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, FieldInequalityAt d (1 / ((n : ℝ) + 1)) (A d n)

def weierstrassIntegralPointBound (c : ℝ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def thueIntBound (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ projectiveRootCount ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → homogeneousEval2 n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def thueMahlerIntBound (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ projectiveRootCount ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      homogeneousEval2 n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def perfectPowerExponentBound (k H c : ℕ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ k → (∀ i, |f.coeff i| ≤ (H : ℤ)) → 2 ≤ (f.rootSet ℂ).ncard →
    ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def unitEquationFamily (C : ℕ → ℕ) : Prop := ∀ d, SUnitEquationBoundAt d (C d)

def threeSquaresFamily (C : ℕ → ℕ) : Prop := ∀ d, ThreeSquareDifferencesBoundAt d (C d)

def cubicSquareFamily (C : ℕ → ℕ) : Prop := ∀ d, SplitCubicHeightBoundAt d (C d)

def twoRootSuperellipticFamily (C : ℕ → ℕ) : Prop := ∀ d, TwoPowerDifferencesBoundAt d (C d)

def hyperellipticFamily (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 3 ≤ k → SuperellipticHeightBoundAt d k {2} (C d k)

def superellipticFamily (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 2 ≤ k → SuperellipticHeightBoundAt d k {m | 3 ≤ m} (C d k)

def thueMahlerFamily (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d n N : ℕ, ∀ ε : ℝ, 3 ≤ n → 1 / ((N : ℝ) + 1) ≤ ε → BinaryFormHeightBoundAt d n ε (C d n N)

def generalizedFermatFamily (C : ℕ → ℕ) : Prop := ∀ d, GeneralizedFermatBoundAt d (C d)

def ellipticIntegralPointConst (c : ℕ) : Prop := weierstrassIntegralPointBound c

def thueIntFamily (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → thueIntBound n (C n)

def thueMahlerIntFamily (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → thueMahlerIntBound n (C n)

def perfectPowerFamily (C : ℕ → ℕ → ℕ) : Prop := ∀ k H, perfectPowerExponentBound k H (C k H)

end ReciprocalBoundConsequences
