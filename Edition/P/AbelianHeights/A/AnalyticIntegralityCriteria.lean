/- Reading edition
Defines hypotheses on continuity of polynomial roots, lifting complex points through
integral and dominant maps, and polynomial growth bounds, with implications deriving
integrality from analytic size bounds on complex points.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Filter Topology

def rootsContinuous : Prop :=
  ∀ q : Polynomial ℂ, q.Monic → ∀ z : ℂ, q.IsRoot z → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ q' : Polynomial ℂ, q'.Monic → q'.natDegree = q.natDegree →
      (∀ i, ‖q'.coeff i - q.coeff i‖ < δ) → ∃ z' : ℂ, q'.IsRoot z' ∧ ‖z' - z‖ < ε

def integralFiberLifting : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (d : ℕ)
    (t : Fin d → A), AlgebraicIndependent ℂ t →
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range t)) A →
    ∀ (x₀ : A →ₐ[ℂ] ℂ) (s : ℕ → Fin d → ℂ), Tendsto s atTop (𝓝 fun i => x₀ (t i)) →
      ∃ x : ℕ → (A →ₐ[ℂ] ℂ), (∀ n i, x n (t i) = s n i) ∧
        ∀ a : A, Tendsto (fun n => x n a) atTop (𝓝 (x₀ a))

def dominantGenericLifting : Prop :=
  ∀ (B A : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (ι : B →ₐ[ℂ] A),
    Function.Injective ι → ∀ h : A, h ≠ 0 → ∃ u : B, u ≠ 0 ∧
      ∀ y : B →ₐ[ℂ] ℂ, y u ≠ 0 → ∃ x : A →ₐ[ℂ] ℂ, x h ≠ 0 ∧ x.comp ι = y

def denseNonvanishingApprox : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (u : B), u ≠ 0 →
    ∀ y₀ : B →ₐ[ℂ] ℂ, ∃ y : ℕ → (B →ₐ[ℂ] ℂ), (∀ n, y n u ≠ 0) ∧
      ∀ b : B, Tendsto (fun n => y n b) atTop (𝓝 (y₀ b))

def liftingApproxSequence : Prop :=
  ∀ (B A : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (ι : B →ₐ[ℂ] A),
    Function.Injective ι → ∀ h : A, h ≠ 0 → ∀ y₀ : B →ₐ[ℂ] ℂ,
      ∃ x : ℕ → (A →ₐ[ℂ] ℂ), (∀ n, x n h ≠ 0) ∧
        ∀ b : B, Tendsto (fun n => x n (ι b)) atTop (𝓝 (y₀ b))

def nonIntegralInverseNonunit : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (r : K), r ≠ 0 → ¬ IsIntegral R r →
    ¬ IsUnit (⟨r⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
      Algebra.adjoin R ({r⁻¹} : Set K))

def integralDependenceOfUnitSpan : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] (m : ℕ) (s : Fin m → A) (r : A), r ≠ 0 →
    Ideal.span (Set.range fun j => (⟨algebraMap A (FractionRing A) (s j) /
        algebraMap A (FractionRing A) r, Algebra.subset_adjoin ⟨j, rfl⟩⟩ :
          Algebra.adjoin A (Set.range fun j => algebraMap A (FractionRing A) (s j) /
            algebraMap A (FractionRing A) r))) = ⊤ →
      ∃ p : Polynomial A, p.Monic ∧
        (∀ i, p.coeff i ∈ Ideal.span (Set.range s) ^ (p.natDegree - i)) ∧ p.eval r = 0

def polyBoundImpliesIntegral : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (m k : ℕ)
    (s : Fin m → A) (r h : A) (C : ℝ), h ≠ 0 →
    (∀ φ : A →ₐ[ℂ] ℂ, φ h ≠ 0 → ‖φ r‖ ≤ C * (1 + ∑ j, ‖φ (s j)‖) ^ k) →
      IsIntegral (Algebra.adjoin ℂ (Set.range s)) r

def linearBoundImpliesIdealIntegral : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (m : ℕ)
    (s : Fin m → A) (r h : A) (C : ℝ), h ≠ 0 →
    (∀ φ : A →ₐ[ℂ] ℂ, φ h ≠ 0 → ‖φ r‖ ≤ C * ∑ j, ‖φ (s j)‖) →
      ∃ p : Polynomial A, p.Monic ∧
        (∀ i, p.coeff i ∈ Ideal.span (Set.range s) ^ (p.natDegree - i)) ∧ p.eval r = 0

def fiberLiftingOfRootContinuity : Prop := rootsContinuous → integralFiberLifting

def denseApproxOfFiberLifting : Prop := integralFiberLifting → denseNonvanishingApprox

def liftingApproxOfDominance : Prop := dominantGenericLifting → denseNonvanishingApprox → liftingApproxSequence

def integralityOfPolyBound : Prop := liftingApproxSequence → nonIntegralInverseNonunit → polyBoundImpliesIntegral

def idealIntegralityOfLinearBound : Prop := liftingApproxSequence → integralDependenceOfUnitSpan → linearBoundImpliesIdealIntegral

end ArithmeticCore.AbelianHeights2
