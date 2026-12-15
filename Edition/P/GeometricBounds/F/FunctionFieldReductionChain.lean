/- Reading edition
Defines regularity away from a Laurent point, good reduction data for function fields over
number fields, and a chain of implications assembling bounded coordinates and height
bounds.
-/

import P.GeometricBounds.F.FunctionFieldDifferentialBounds
import P.GeometricBounds.G.GenusDiskHeightProofSkeleton
import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations
open Approximation3 (IsGenusGapAlgebra)
open ArithmeticModel (FinitePlaceFacts)

def IsRegularAwayFromCenter {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) : Prop :=
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P

def forAllLocalDerivations (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], ℕ → (K →ₐ[k] k⸨X⸩) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩), HasRiemannRochGenus k K g →
    (∃ t, (j t).order = 1) → P g j

def IntegralClosureProperties : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin k {φ}) K) ∧
    (∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f)) ∧
    (∀ m f, f ∈ polePowerSpace k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {φ}) f → ∀ᶠ m in atTop, f ∈ polePowerSpace k φ m

def PlaceProperties : Prop := forAllLocalDerivations fun {k K} _ _ _ _ j => (∀ y, y ∈ regularOff2 j ↔ ∃ f, IsRegularAwayFromCenter j f ∧ j f = y) ∧
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P

def PoleFunctionExists : Prop := forAllLocalDerivations fun _ j => ∃ y, IsRegularAwayFromCenter j y ∧ (j y).order < 0

def RegularRingFacts : Prop := forAllLocalDerivations fun g j => IsGenusGapAlgebra g (regularOff2 j) ∧ IsIntegrallyClosed (regularOff2 j) ∧
  ∀ f, ∃ c ≠ 0, IsRegularAwayFromCenter j c ∧ IsRegularAwayFromCenter j (c * f)

def MainInputs : Prop := ∀ (k : Type) [Field k] [PerfectField k] (g : ℕ) (C : SaturatedFiltration k g), C.IsStandard →
  IsIntegrallyClosed C.ring → C.DetectsGeometricGoodReduction fun _ : Unit => 1

structure FrobeniusPointReduction (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) : Type 1 where
  w : FinitePlace F
  O : Subring F
  V : ValuationSubring K
  κ : Type
  L : Type
  [small : Field κ]
  [exists_section_attaining_component_bound : Field L]
  [algebra : Algebra κ L]
  ρ : V →+* L
  φ : V
  mem : ∀ a, (a ∈ O ↔ w a ≤ 1) ∧ (algebraMap F K a ∈ V ↔ w a ≤ 1)
  surjective_to_field : Function.Surjective ρ
  constants : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range
  genus2 : HasRiemannRochGenus F K g ∧ HasRiemannRochGenus κ L g
  regular : ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K

attribute [instance] FrobeniusPointReduction.small FrobeniusPointReduction.exists_section_attaining_component_bound FrobeniusPointReduction.algebra

def ForAllReductions (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}, FrobeniusPointReduction F K g → Prop) :
    Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (D : FrobeniusPointReduction F K g), P D

def LocalAlgebraProperties : Prop := ForAllReductions fun {F K} _ _ _ _ _ D => Finite D.κ ∧ (∀ f, D.ρ f = 0 ↔ D.V.valuation f.1 < 1) ∧
  (∀ f : K, ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a)) ∧ ∀ ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K),
    Module.Finite (Algebra.adjoin D.O {ψ}) (integralClosure (Algebra.adjoin D.O {ψ}) K) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin D.O {ψ}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {ψ}) f

def ReductionPreservesDimension : Prop := ForAllReductions fun {F K} _ _ _ _ _ D => ∀ W : Submodule F K, FiniteDimensional F W →
  ∃ W' : Submodule D.κ D.L, (W' : Set D.L) = D.ρ '' {f | f.1 ∈ W} ∧ finrank D.κ W' = finrank F W

def IntegralClosureReductionSurjective : Prop := ForAllReductions fun D => ∀ y : D.L, IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y ↔
  ∃ f : D.V, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1 ∧ D.ρ f = y

def FrobeniusPointReduction.IsAdmissibleExpansion {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : FrobeniusPointReduction F K g)
    (j : K →ₐ[F] F⸨X⸩) : Prop := (∃ t, (j t).order = 1) ∧ 0 ≤ (j D.φ.1).order ∧ (j D.φ.1).coeff 0 ∈ D.O

def IntegralLocalParameterExistence : Prop := ForAllReductions fun {_ K} _ _ _ _ _ D => ∀ j, D.IsAdmissibleExpansion j → ∃ s u : K,
  IsIntegral (Algebra.adjoin D.O {D.φ.1}) s ∧ IsIntegral (Algebra.adjoin D.O {D.φ.1}) u ∧ (j s).order = 1 ∧
    D.V.valuation s = 1 ∧ D.w ((j u).coeff 0) = 1 ∧ ∀ f : K, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f →
      0 ≤ (j f).order ∧ (j f).coeff 0 ∈ D.O ∧ ((j f).coeff 0 = 0 → IsIntegral (Algebra.adjoin D.O {D.φ.1}) (u * f / s))

def CompatibleExpansionReductionExistence : Prop := ForAllReductions fun {F _} _ _ _ _ _ D => ∀ j, D.IsAdmissibleExpansion j → ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩)
  (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩), IsLeadingScaledAuto μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
    ∀ f : D.V, IsRegularAwayFromCenter j f.1 → IsRegularAwayFromCenter j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

def ImportedModel : Prop := ForAllReductions fun {F _} _ _ _ _ {g} D => ∀ j, 0 < g → D.IsAdmissibleExpansion j → ∃ (C : SaturatedFiltration D.O g) (μ : Fˣ)
  (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.IsStandard ∧ (C.DetectsGeometricGoodReduction fun _ : Unit => 1) ∧ IsLeadingScaledAuto μ Φ ∧
    (regularOff2 j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map D.O.subtype).ring

def GenusGapFiltrationRealization : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  HasRiemannRochGenus F K g → (∃ t, (j t).order = 1) → IsGenusGapAlgebra g (regularOff2 j) ∧
    (∃ C : SaturatedFiltration F g, C.IsStandard ∧ (C.DetectsGeometricGoodReduction fun _ : Unit => 1) ∧ C.ring = regularOff2 j) ∧
    ∀ w : FinitePlace F, HasGoodGenusReduction K g w.1 → ∃ (O : Subring F) (C : SaturatedFiltration O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩),
      (∀ a, a ∈ O ↔ w a ≤ 1) ∧ C.IsStandard ∧ (C.DetectsGeometricGoodReduction fun _ : Unit => 1) ∧ IsLeadingScaledAuto μ Φ ∧
        (regularOff2 j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map O.subtype).ring

def SchemeSetting2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  HasRiemannRochGenus F K g → (∃ t, (j t).order = 1) → IsPointedCurve2 g (regularOff2 j) ∧
    ∀ w : FinitePlace F, w (small g) = 1 → HasGoodGenusReduction K g w.1 → HasSmoothIntegralModel g (regularOff2 j) w.1

def FormsBoundImpliesVector : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ),
  FormsLe2 m A h → VectorDifferentialHeightBound m A h

def UniformToFunctionFieldBound : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → UniformDifferentialHeightBound g r ε B →
  FunctionFieldDifferentialBound g r ε (B + 2 * r * small g)

def SchemeSettingGivesBound : Prop := SchemeSetting2 → UniformToFunctionFieldBound

def ClosureGivesPlaceFacts : Prop := IntegralClosureProperties → PlaceProperties

def PlaceFactsGivePole : Prop := IntegralClosureProperties → PlaceProperties → PoleFunctionExists

def PoleGivesRegularRing : Prop := CellDecomposition → IntegralClosureProperties → PlaceProperties → PoleFunctionExists → RegularRingFacts

def TensorDomainOfFieldProperties : Prop := CellDecomposition → MainInputs

def ReductionDimensionOfScaledPeriods : Prop := IntegralClosureProperties → LocalAlgebraProperties → ReductionPreservesDimension

def IntegralLiftsFromDimensionPreservation : Prop := IntegralClosureProperties → LocalAlgebraProperties → ReductionPreservesDimension → IntegralClosureReductionSurjective

def LocalParameterFromIntegralLifts : Prop := IntegralClosureProperties → LocalAlgebraProperties → IntegralClosureReductionSurjective → IntegralLocalParameterExistence

def ParameterGivesExpansion : Prop := CellDecomposition → IntegralClosureProperties → PlaceProperties → LocalAlgebraProperties → IntegralClosureReductionSurjective → IntegralLocalParameterExistence → CompatibleExpansionReductionExistence

def ImportedModelFromSeries : Prop := CellDecomposition → PlaceProperties → RegularRingFacts → MainInputs → LocalAlgebraProperties → ReductionPreservesDimension → CompatibleExpansionReductionExistence → ImportedModel

def ModelGivesBoundedCoords : Prop := CellDecomposition → RegularRingFacts → MainInputs → ImportedModel → GenusGapFiltrationRealization

def PlacesAndFormsGiveBound : Prop := FinitePlaceFacts → FormsBoundImpliesVector → SchemeSettingGivesBound

structure AuxiliaryParameterEstimates : Prop where
  closure : IntegralClosureProperties
  regular : LocalAlgebraProperties
  placeData4 : FormsBoundImpliesVector
  place_properties : ClosureGivesPlaceFacts
  closureBound : PlaceFactsGivePole
  order_nonpos_and_gap_encard_eq : PoleGivesRegularRing
  mainInputs_holds : TensorDomainOfFieldProperties
  dimension : ReductionDimensionOfScaledPeriods
  surjective_to_field : IntegralLiftsFromDimensionPreservation
  parameter : LocalParameterFromIntegralLifts
  expansion : ParameterGivesExpansion
  model : ImportedModelFromSeries
  exists_simultaneous_scaled_bounds : ModelGivesBoundedCoords
  placeBound : PlacesAndFormsGiveBound

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (c : CellDecomposition) (p : FinitePlaceFacts) :
    GenusGapFiltrationRealization ∧ SchemeSettingGivesBound := by
  have place_properties := s.place_properties s.closure
  have closureBound := s.closureBound s.closure place_properties
  have order_nonpos_and_gap_encard_eq := s.order_nonpos_and_gap_encard_eq c s.closure place_properties closureBound
  have mainInputs_holds := s.mainInputs_holds c
  have dimension := s.dimension s.closure s.regular
  have surjective_to_field := s.surjective_to_field s.closure s.regular dimension
  have parameter := s.parameter s.closure s.regular surjective_to_field
  have expansion := s.expansion c s.closure place_properties s.regular surjective_to_field parameter
  have model := s.model c place_properties order_nonpos_and_gap_encard_eq mainInputs_holds s.regular dimension expansion
  have exists_simultaneous_scaled_bounds := s.exists_simultaneous_scaled_bounds c order_nonpos_and_gap_encard_eq mainInputs_holds model
  have placeBound := s.placeBound p s.placeData4
  exact ⟨exists_simultaneous_scaled_bounds, placeBound⟩

end ArithmeticCore.MilnorWood2.Field
