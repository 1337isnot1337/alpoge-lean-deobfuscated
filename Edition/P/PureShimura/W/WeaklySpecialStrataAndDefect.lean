/- Reading edition
Defines weakly special subvarieties as Γ-orbits of rational Lie strata, their defect and
optimality, and states dimension formulas, an Ax–Lindemann type curve bound and finiteness
of optimal types.
-/

import P.PureShimura.L.LieDomainZilberPinkFormulation

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def realSpanOfRat (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

def IsCompatibleSubalgebra (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  J ∈ hermitianDomain2 L J₀ ∧ (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ ∀ x ∈ U, (ad L ℝ J *ᵥ fun i => (x i : ℝ)) ∈ realSpanOfRat U

def leftLeaf (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ γ ∈ Γ, ∃ y' ∈ hermitianDomain2 L J₀, y' - J ∈ realSpanOfRat U ∧ y = act2 γ y'}

def IsWeaklySpecial (S : Set (Fin n → ℝ)) : Prop := ∃ U J, IsCompatibleSubalgebra L J₀ U J ∧ S = leftLeaf L J₀ Γ U J

def specialDefect2 (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, IsWeaklySpecial L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def IsOptimalIn (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety2 L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety2 L J₀ Γ W' → W ⊂ W' → W' ⊆ V → specialDefect2 L J₀ Γ W < specialDefect2 L J₀ Γ W'

def SpecialDimensionFormula : Prop :=
  (∀ U J, IsCompatibleSubalgebra L J₀ U J → Subvariety2 L J₀ Γ (leftLeaf L J₀ Γ U J) ∧ dim L J₀ Γ (leftLeaf L J₀ Γ U J) =
    Module.finrank ℝ ↥(realSpanOfRat U ⊓ LinearMap.range (ad L ℝ J).mulVecLin) / 2) ∧
  ∀ W, Subvariety2 L J₀ Γ W → ∃ S, IsLeast {S | IsWeaklySpecial L J₀ Γ S ∧ W ⊆ S} S

def HasPolynomialRelations {κ : Type} (a : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (a + 1) → κ, ∃ P : MvPolynomial (Fin (a + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval (fun i => f t (j i)) P = 0

def HolomorphicCurveDimensionBound : Prop :=
  ∀ (y : ℂ → Fin n → ℝ) (B : ℂ → Frame2 L J₀), DifferentiableOn ℂ B (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0 : ℂ) 1, IsAdaptedFrame2 L J₀ (y t) (B t)) → (∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0) →
    ∃ S, IsWeaklySpecial L J₀ Γ S ∧ y '' Metric.ball 0 1 ⊆ S ∧ ∀ V a, Subvariety2 L J₀ Γ V → y '' Metric.ball 0 1 ⊆ V →
      HasPolynomialRelations a (fun t (p : Fin n × Fin (complexDimension2 L J₀)) => B t p.1 p.2) → dim L J₀ Γ S < a + dim L J₀ Γ V

def FinitelyManyOptimalTypes : Prop :=
  ∀ V, Subvariety2 L J₀ Γ V → ∃ 𝒰 : Set (Submodule ℚ (Fin n → ℚ)), 𝒰.Finite ∧ ∀ W, IsOptimalIn L J₀ Γ V W →
    ∃ U ∈ 𝒰, ∃ J, IsCompatibleSubalgebra L J₀ U J ∧ IsLeast {S | IsWeaklySpecial L J₀ Γ S ∧ W ⊆ S} (leftLeaf L J₀ Γ U J)

def WellDefinednessStatements : Prop :=
  ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ periodPoints2 L → IsArithmeticSubgroup L J₀ Γ →
    FinitenessConditions L J₀ Γ ∧ SpecialDimensionFormula L J₀ Γ ∧ HolomorphicCurveDimensionBound L J₀ Γ ∧ FinitelyManyOptimalTypes L J₀ Γ

end PureShimura2
