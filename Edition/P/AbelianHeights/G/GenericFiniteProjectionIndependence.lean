/- Reading edition
Defines the leading-form cone of an ideal and integrality over projection coordinates, and
states the reduction showing generic linear projections avoid the cone and give
algebraically independent coordinates.
-/

module
public import P.AbelianHeights.G.GenericLinearProjectionCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {ι : Type}

def leadingFormCone (P : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {v | ∀ f ∈ P, eval v (homogeneousComponent f.totalDegree f) = 0}

def IntegralOverProjection2 (P : Ideal (MvPolynomial ι ℂ)) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Prop :=
  ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
    ∀ x ∈ zeroLocus ℂ P, nestedEval E (fun j => eval x (coord j)) (x i) = 0

def IntegralityFromConeAvoidance : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ) (a : Fin d → ι → ℂ),
    (∀ v ∈ leadingFormCone P, (∀ j, ∑ i, a j i * v i = 0) → v = 0) →
      IntegralOverProjection2 P (linearProjectionCoordinates a)

def GenericProjectionAvoidsCone : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d), P.IsPrime → 𝒢.IsGenericProjection P h →
      ∀ᵐ a : Fin d → ι → ℂ, ∀ v ∈ leadingFormCone P, (∀ j, ∑ i, a j i * v i = 0) → v = 0

def IntegralProjectionIndependent : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d) (coord : Fin d → MvPolynomial ι ℂ), P.IsPrime →
    𝒢.IsGenericProjection P h → IntegralOverProjection2 P coord →
      ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P

def GenericProjectionAssembly : Prop :=
  IntegralityFromConeAvoidance → GenericProjectionAvoidsCone → IntegralProjectionIndependent → GenericFiniteIndependentProjection

end ArithmeticCore.AbelianHeights2
