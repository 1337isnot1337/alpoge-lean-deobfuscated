/- Reading edition
Defines genus and arithmetic height hypotheses, formulates computable height bounds for
higher genus curves, and states conditional algorithms enumerating rational and number
field points.
-/

import Mathlib

namespace EffectiveCurvePoints

open NumberField Height MvPolynomial IsDedekindDomain IntermediateField Module
open scoped WithZero

abbrev AlgNumbers := AlgebraicClosure ℚ

section
variable (F : Type) [Field F] [Algebra AlgNumbers F]

def Place2 := {v : Valuation F ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgNumbers, a ≠ 0 → v (algebraMap AlgNumbers F a) = 1}

def HasEventualRiemannRochDimension (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place2 F →₀ ℤ, N ≤ D.degree →
  (finrank AlgNumbers (Submodule.span AlgNumbers {f : F | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def IsIrreducibleHighGenusCurve (G : MvPolynomial (Fin 2) AlgNumbers) : Prop :=
  Irreducible G ∧ (∀ u v : RatFunc AlgNumbers, aeval ![u, v] G = 0 → ∃ a b, u = RatFunc.C a ∧ v = RatFunc.C b) ∧
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgNumbers F) (x y : F) (g : ℕ),
      Transcendental AlgNumbers x ∧ AlgNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ HasEventualRiemannRochDimension F g

noncomputable def bivariateOfCoeffLists {R : Type} [CommRing R] (l : List (List R)) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range (l.getD j []).length,
    C ((l.getD j []).getD i 0) * X 0 ^ i * X 1 ^ j

def FieldInequalityAt (n c : ℕ) : Prop := ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
  (a + b) ^ n ≤ c * (∏ p ∈ (a * b * (a + b)).primeFactors, p) ^ (n + 1)

noncomputable def logRadical3 {K : Type} [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)

def AbcHeightBound (K : Type) [Field K] [NumberField K] (n c : ℕ) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ (1 + 1 / n) * logRadical3 x + c

def Small2 (n : ℕ) (K : Type) [Field K] [NumberField K] : Prop := finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n

def Good [Primcodable AlgNumbers] : Prop := (Computable₂ fun a b : AlgNumbers => a + b) ∧ Computable₂ fun a b : AlgNumbers => a * b

def RationalHeightBoundFromAbc : Prop :=
  ∃ (E : List (List ℤ) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ g, IsIrreducibleHighGenusCurve (map (Int.castRingHom AlgNumbers) (bivariateOfCoeffLists g)) → ∃ n ∈ E g, 0 < n ∧ ∀ c, FieldInequalityAt n c →
      ∀ x y : ℚ, aeval ![x, y] (bivariateOfCoeffLists g) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def EffectiveCurveHeightBoundOfAbc : Prop :=
  ∀ [Primcodable AlgNumbers], Good → ∃ (E : List (List AlgNumbers) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ l, IsIrreducibleHighGenusCurve (bivariateOfCoeffLists l) → ∃ e ∈ E l, ∀ (n c : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers),
      e ≤ n → Small2 n K → AbcHeightBound K (2 * n + 1) c →
        ∀ x y : K, eval ![i x, i y] (bivariateOfCoeffLists l) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def EffectiveIntegerAbc : Prop := ∃ C : ℕ → ℕ, Computable C ∧ ∀ n, 0 < n → FieldInequalityAt n (C n)

def ArithBounds : Prop := ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K], Small2 n K → AbcHeightBound K n (C n)

def ComputableRationalPoints : Prop :=
  ∃ A : List (List ℤ) →. List (ℤ × ℤ × ℤ), Partrec A ∧ ∀ g, IsIrreducibleHighGenusCurve (map (Int.castRingHom AlgNumbers) (bivariateOfCoeffLists g)) →
    ∃ out ∈ A g, ∀ x y : ℚ, aeval ![x, y] (bivariateOfCoeffLists g) = 0 ↔
      ∃ P ∈ out, P.2.2 ≠ 0 ∧ x = P.1 / P.2.2 ∧ y = P.2.1 / P.2.2

def EnumerationSpecification : Prop :=
  ∀ [Primcodable AlgNumbers], Good → ∃ A : AlgNumbers × List (List AlgNumbers) →. List (AlgNumbers × AlgNumbers), Partrec A ∧
    ∀ α l, IsIrreducibleHighGenusCurve (bivariateOfCoeffLists l) → ∃ out ∈ A (α, l), ∀ x y,
      (x, y) ∈ out ↔ x ∈ ℚ⟮α⟯ ∧ y ∈ ℚ⟮α⟯ ∧ eval ![x, y] (bivariateOfCoeffLists l) = 0

def IntegralAndThueCorollaries : Prop :=
  (∃ _ : Primcodable AlgNumbers, Good) ∧ RationalHeightBoundFromAbc ∧ EffectiveCurveHeightBoundOfAbc ∧ (EffectiveIntegerAbc → ComputableRationalPoints) ∧ (ArithBounds → EnumerationSpecification)

end EffectiveCurvePoints
