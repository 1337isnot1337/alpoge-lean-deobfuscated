/- Reading edition
Defines dimension estimates and reconstruction criteria for Laurent series subalgebras and
specifies how the estimates imply the function field properties.
-/

import P.GeometricBounds.F.FunctionFieldReductionChain

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
open Genus2 Genus2.LaurentFiltrations
open Approximation3 (IsGenusGapAlgebra)

def IsFractionFieldExpansion {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (A : Subalgebra k k⸨X⸩) : Prop :=
  A ≤ j.range ∧ ∀ f, ∃ c ∈ A, c ≠ 0 ∧ c * j f ∈ A

def PolePowerDimensionEstimate : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → ∃ c : ℤ, ∀ m : ℕ, |(finrank k (polePowerSpace k φ m) : ℤ) - m * finrank k⟮φ⟯ K| ≤ c

def IdealPoleDimensionFormula : Prop := ∀ (k : Type) [Field k] (g d : ℕ) (A : Subalgebra k k⸨X⸩) (I : Ideal A) (W : Submodule k A),
  IsGenusGapAlgebra g A → I ≠ ⊥ → (∀ f, f ∈ W ↔ f ∈ I ∧ -(d : ℤ) ≤ f.1.order) → finrank k (A ⧸ I) + 3 * g ≤ d →
    finrank k W + g + finrank k (A ⧸ I) = d + 1

def RiemannRochGenusRealization : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩)
  (A : Subalgebra k k⸨X⸩), IsGenusGapAlgebra g A → IsIntegrallyClosed A → IsFractionFieldExpansion j A →
    HasRiemannRochGenus k K g ∧ (∃ t, (j t).order = 1) ∧ regularOff2 j = A

def PointedCurveFieldRealization : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g → IsPointedCurve2 g A →
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (j : K →ₐ[F] F⸨X⸩), HasRiemannRochGenus F K g ∧ (∃ t, (j t).order = 1) ∧
    regularOff2 j = A ∧ ∀ w : FinitePlace F, HasSmoothIntegralModel g A w.1 → HasGoodGenusReduction K g w.1

def WeightBoundFromIntegralClosure : Prop := IntegralClosureProperties → PolePowerDimensionEstimate

def IdealDimensionFromCells : Prop := CellDecomposition → IdealPoleDimensionFormula

def RiemannRochGenusFromInputs : Prop := CellDecomposition → IntegralClosureProperties → PlaceProperties → PolePowerDimensionEstimate → IdealPoleDimensionFormula → RiemannRochGenusRealization

structure RiemannRochGenusSteps : Prop where
  slope : WeightBoundFromIntegralClosure
  hCurve3 : IdealDimensionFromCells
  riemann_roch_genus_realization : RiemannRochGenusFromInputs

theorem RiemannRochGenusSteps.top (s : RiemannRochGenusSteps) (c : CellDecomposition) (l : IntegralClosureProperties) (p : PlaceProperties) :
    RiemannRochGenusRealization := by
  have slope := s.slope l
  have hCurve3 := s.hCurve3 c
  have riemann_roch_genus_realization := s.riemann_roch_genus_realization c l p slope hCurve3
  exact riemann_roch_genus_realization

end ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
