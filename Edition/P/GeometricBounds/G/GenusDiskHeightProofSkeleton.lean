/- Reading edition
Defines the propositional framework for a height argument on genus g Laurent subalgebras,
covering plane models, local coefficient bounds at finite and complex places, base change
and mean value inputs, and chains these into a final height bound.
-/

import P.GeometricBounds.D.DifferentialHeightStatements
import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open NumberField Module MeasureTheory Metric
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Approximation3
open Genus2 Genus2.LaurentFiltrations

def IsGenusGapAlgebra {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def IsPlaneModelPair {E : Type} [Field E] (A : Subalgebra E E⸨X⸩) (S : Set E) (k : ℕ) (y z : E⸨X⸩) : Prop := y ∈ A ∧ z ∈ A ∧
  IsMonicPole k y ∧ IsMonicPole (k + 1) z ∧ SupportedIn S y ∧ SupportedIn S z ∧ ∀ a ∈ A, IsIntegral (Algebra.adjoin E {y}) a ∧
    ∃ c ∈ Algebra.adjoin E {y}, c ≠ 0 ∧ c * a ∈ Algebra.adjoin E {y, z}

def AuxiliaryBounds3 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E), 0 < g → IsGenusGapAlgebra g A → IsSmoothFormDisk g v ι μ →
  ∃ (Ψ : F⸨X⸩ →+* E⸨X⸩) (J y z : E⸨X⸩), (∀ a : A, Ψ a.1 = ι a) ∧
    (∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) ∧
    (∀ (m : ℕ) (f : F⸨X⸩), (∀ n < 0, f.coeff n = 0) → (∀ n < 0, (Ψ f * J ^ m).coeff n = 0) ∧
      (Ψ f * J ^ m).coeff 0 = μ ^ m * algebraMap F E (f.coeff 0)) ∧
    IsPlaneModelPair (Algebra.adjoin E (Set.range ι)) {a | v a ≤ 1} (2 * g) y z

def NonarchBoundedSeriesRing : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : FinitePlace E),
  ∃ (B : Subalgebra E E⸨X⸩) (O : ValuationSubring E⸨X⸩), (∀ f, f ∈ B ↔ ∃ c, SupportedIn {a | w a ≤ c} f) ∧
    (∀ f ∈ B, f ∈ O ↔ SupportedIn {a | w a ≤ 1} f) ∧ (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧
    (∀ f ∈ B, LaurentSeries.derivative E f ∈ B) ∧
    ∀ u ∈ Subfield.closure (B : Set E⸨X⸩), LaurentSeries.derivative E u / u ∈ O

def NonarchLeadingBound : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g m : ℕ)
  (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g →
  0 < m → IsGenusGapAlgebra g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsSmoothFormDisk g w.1 ι μ → IsPluriform2 m A η →
    IsIntegralForm2 m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def ConvergentLaurentAlgebra : Prop := ∃ (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ), (∀ f, SupportedIn {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (ball 0 1))

def PlaneModelInjectiveNearZero : Prop := ∀ (k : ℕ) (y z : ℂ⸨X⸩) (s s' a b : ℂ), IsMonicPole k y → IsMonicPole (k + 1) z →
  SupportedIn {a | ‖a‖ ≤ 1} y → SupportedIn {a | ‖a‖ ≤ 1} z → (∀ t ∈ ({s, s'} : Set ℂ), t ∈ ball (0 : ℂ) (1 / 50) \ {0} ∧
    HasSum (fun n : ℤ => y.coeff n * t ^ n) a ∧ HasSum (fun n : ℤ => z.coeff n * t ^ n) b) → s = s'

def AreaMeanValueInequalities : Prop := (∀ (f : ℂ → ℂ) (r p : ℝ), 0 < r → 0 < p → DifferentiableOn ℂ f (ball 0 r) →
    ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2) ≤ ∫⁻ s in ball (0 : ℂ) r, ‖f s‖ₑ ^ p) ∧
  ∀ (φ : ℂ → ℂ) (G : ℂ → ENNReal) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U → AEMeasurable G (volume.restrict U) →
    ∫⁻ s in U, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T : ℂ, ∑' s : {s // s ∈ U ∧ φ s = T}, G s

def ArchimedeanLeadingBound : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g m : ℕ) (A : Subalgebra F F⸨X⸩)
  (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → IsGenusGapAlgebra g A →
  IsSmoothFormDisk g (InfinitePlace.mk σ).1 ι μ → IsPluriform2 m A η → HasUnitMass2 m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def FieldProperties : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  (∀ a : InfinitePlace F → ℝ, ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
    finrank F E * ∑ v : InfinitePlace F, v.mult * a v) ∧ ∃ r : FinitePlace E → FinitePlace F,
    (∀ w a, w (algebraMap F E a) ≤ 1 ↔ r w a ≤ 1) ∧ ∀ a : FinitePlace F → F, {v : FinitePlace F | v (a v) ≠ 1}.Finite →
      {w : FinitePlace E | w (algebraMap F E (a (r w))) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a (r w)))) = finrank F E * ∑ᶠ v : FinitePlace F, Real.log (v (a v))

def BaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (h : ℝ), IsGenusGapAlgebra g A → IsGenusGapAlgebra g (extend2 A E) ∧
    (ArithmeticHeightBound g A h → ArithmeticHeightBound g (extend2 A E) (finrank F E * h))

def CanonicalHeightOfPairHeight : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ), 0 < g →
  0 < m → IsGenusGapAlgebra g A → ArithmeticHeightBound g A h → FormsLe2 m A (m * (h + 4 * finrank ℚ F))

def PointHeightTransfer : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → PointHeightAt2 g r ε B → UniformDifferentialHeightBound g r ε (B + 4 * r)

def PlaneModelFromCells : Prop := CellDecomposition → AuxiliaryBounds3

def NonarchBoundFromModel : Prop := AuxiliaryBounds3 → NonarchBoundedSeriesRing → NonarchLeadingBound

def ArchBoundFromModel : Prop := AuxiliaryBounds3 → ConvergentLaurentAlgebra → PlaneModelInjectiveNearZero → AreaMeanValueInequalities → ArchimedeanLeadingBound

def BaseChangeFromCells : Prop := CellDecomposition → FieldProperties → BaseChange

def PairHeightFromLocalBounds : Prop := NonarchLeadingBound → ArchimedeanLeadingBound → FieldProperties → CanonicalHeightOfPairHeight

def PointHeightFromPairHeight : Prop := BaseChange → CanonicalHeightOfPairHeight → PointHeightTransfer

structure AuxiliaryParameterEstimates : Prop where
  approximation3 : NonarchBoundedSeriesRing
  convergent : ConvergentLaurentAlgebra
  momentData : PlaneModelInjectiveNearZero
  area_mean_value_inequalities2 : AreaMeanValueInequalities
  slot_optional_label_card_le : FieldProperties
  pull : PlaneModelFromCells
  pullbackProperty : NonarchBoundFromModel
  momentTransfer : ArchBoundFromModel
  baseChange : BaseChangeFromCells
  positive_genus_divisor_reduction : PairHeightFromLocalBounds
  baseChangeResult : PointHeightFromPairHeight

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (c : CellDecomposition) :
    PointHeightTransfer := by
  have pull := s.pull c
  have pullbackProperty := s.pullbackProperty pull s.approximation3
  have momentTransfer := s.momentTransfer pull s.convergent s.momentData s.area_mean_value_inequalities2
  have baseChange := s.baseChange c s.slot_optional_label_card_le
  have positive_genus_divisor_reduction := s.positive_genus_divisor_reduction pullbackProperty momentTransfer s.slot_optional_label_card_le
  have baseChangeResult := s.baseChangeResult baseChange positive_genus_divisor_reduction
  exact baseChangeResult

end ArithmeticCore.MilnorWood2.Approximation3
