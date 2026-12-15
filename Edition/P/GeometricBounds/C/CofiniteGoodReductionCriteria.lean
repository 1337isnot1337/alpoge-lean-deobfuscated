/- Reading edition
States that pointed and ideal good reduction hold at all but finitely many places, and
proves this by combining finitely generated integral models with cofinite reduction of
characters and unramified quotients.
-/

import P.GeometricBounds.D.DivisorHeightReductionFramework
import P.GeometricBounds.P.PlaneCurveHeightReductionInputs

noncomputable section

open NumberField Filter
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2

def GoodReductionCofinite : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve2 g A → (∀ (n : ℕ) (χ : Fin n → A →ₐ[F] F), Function.Injective χ →
    {w : FinitePlace F | ¬ MarkedReduction2 g χ w.1}.Finite) ∧
      ∀ I : Ideal A, I ≠ ⊥ → I.IsRadical → {w : FinitePlace F | ¬ DivisorReduction2 g I w.1}.Finite

namespace StepBounds.CofiniteReduction
open Divisor2

def GoodGeneratorsCofinite : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve2 g A → ∃ T : Finset A, Algebra.adjoin F (T : Set A) = ⊤ ∧ ∀ᶠ w : FinitePlace F in cofinite,
    ∃ (ι : A →ₐ[F] F⸨X⸩) (O : Subring F), IsSmoothIntegralModel g w.1 ι 1 (Algebra.adjoin O (T : Set A))

def CharactersReduceCofinite : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R) (n : ℕ)
  (χ : Fin n → R →ₐ[F] F), Algebra.adjoin F (T : Set R) = ⊤ → Function.Injective χ →
    ∀ᶠ w : FinitePlace F in cofinite, ∀ O : Subring F, (∀ a, a ∈ O ↔ w a ≤ 1) →
      IsBoundedAndSeparated χ (Algebra.adjoin O (T : Set R)) w

def UnramifiedQuotientCofinite : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R)
  (I : Ideal R), I.IsRadical → Module.Finite F (R ⧸ I) → ∀ᶠ w : FinitePlace F in cofinite, ∀ (O : Subring F)
    (B : Subalgebra O R), (∀ a, a ∈ O ↔ w a ≤ 1) → B = Algebra.adjoin O (T : Set R) →
      Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def GoodGeneratorsStep : Prop := Genus2.LaurentFiltrations.CellDecomposition → PlaneCurveHeights.SmoothnessOfNormalFiltration → GoodGeneratorsCofinite

theorem good_reduction_cofinite_of_parts (generators13 : GoodGeneratorsCofinite) (points : CharactersReduceCofinite) (divisor : UnramifiedQuotientCofinite) (discriminantPart : FinitePointedCurveQuotient) :
    GoodReductionCofinite := by
  intro F _ _ g A pos hA
  obtain ⟨T, hT, h⟩ := generators13 F g A pos hA
  refine ⟨fun n χ hχ => eventually_cofinite.1 ?_, fun I h₀ hI => eventually_cofinite.1 ?_⟩
  · filter_upwards [h, points F A T n χ hT hχ] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O b⟩
  · filter_upwards [h, divisor F A T I hI (discriminantPart F g A I hA h₀)] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O _ b rfl⟩

end StepBounds.CofiniteReduction
end ArithmeticCore.MilnorWood2
