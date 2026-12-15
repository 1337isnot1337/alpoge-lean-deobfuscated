/- Reading edition
Defines smooth Laurent curve algebras with g gaps in pole orders, good reduction via
integral smooth models, a source height condition, and states a uniform bound for this
height.
-/

import P.GeometricBounds.R.RootDifferenceHeightStatements

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2

variable {F E : Type} [Field F] [Field E] [Algebra F E]

def IsPointedCurve2 (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  Algebra.Smooth F A ∧ (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def IsSmoothFormDisk (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
    f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1

def HasSmoothIntegralModel (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsSmoothFormDisk g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ n, w ((ι f).coeff n) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def ArithmeticHeightBound (g : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsSmoothFormDisk g v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsSmoothFormDisk g v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def PointHeightAt2 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve2 g A → (∀ w ∉ S, HasSmoothIntegralModel g A w.1) →
    ArithmeticHeightBound g A ((1 + ε) * (primeSum2 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

def CurveReductionHeightExists : Prop := ∀ g r : ℕ, 0 < g → ∀ ε > (0 : ℝ), ∃ B : ℝ, PointHeightAt2 g r ε B

end ArithmeticCore.MilnorWood2
