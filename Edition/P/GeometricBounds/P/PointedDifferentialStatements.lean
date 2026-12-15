/- Reading edition
Defines differentials regular after multiplying by powers vanishing at marked characters,
compatibility of characters under base change, and states a pointed height bound for
constant coefficients.
-/

import P.GeometricBounds.D.DifferentialHeightStatements
import P.GeometricBounds.P.PointedReductionHeightStatements

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def IsPolarForm2 (m : ℕ) (χ : Fin n → A →ₐ[F] F) (η : F⸨X⸩) : Prop := (∀ k < 0, η.coeff k = 0) ∧ ∃ N : ℕ, ∀ c : A,
  (∀ i, χ i c = 0) →
    c.1 ^ N * η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)

def PolarFormsLe2 [NumberField F] (m : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, IsPolarForm2 m χ (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 m A (η v) σ) →
    (∀ v, IsPolarForm2 m χ (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ IsIntegralForm2 m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h

def SamePoints2 (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → extend2 A E →ₐ[E] E) : Prop :=
  ∀ i (a : A) (a' : extend2 A E), a'.1 = a.1.map (algebraMap F E) → χ' i a' = algebraMap F E (χ i a)

def PointedDifferentialHeightBound (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (S : Finset (FinitePlace F)),
  IsPointedCurve2 g A → Function.Injective χ → (∀ w ∉ S, MarkedReduction2 g χ w.1) →
    ∃ χ' : Fin n → extend2 A E →ₐ[E] E, SamePoints2 χ χ' ∧ ∀ m : ℕ, 0 < m → PolarFormsLe2 m χ' (m * finrank F E *
      ((1 + ε) * (primeSum2 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B))

end ArithmeticCore.MilnorWood2
