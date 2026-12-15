/- Reading edition
Formulates valuation approximation, reduction criteria for filtration coordinates, good
reduction of associated systems and a one-dimensional pullback implication for analytic
weights.
-/

import P.GeometricBounds.G.GenusPointHeightBoundAssembly

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace ArithmeticCore.MilnorWood2.Genus2
open Cone

def ResidueApproximationAtSimpleRoot : Prop := ∀ (K₁ K : Type) [Field K₁] [Field K] [Algebra K₁ K] (V : ValuationSubring K) (y : K)
  (F : Polynomial K₁), IntermediateField.adjoin K₁ {y} = ⊤ → F.Monic → (∀ i, algebraMap K₁ K (F.coeff i) ∈ V) →
  Polynomial.aeval y F = 0 → V.valuation (Polynomial.aeval y F.derivative) = 1 → V.valuation (y - 1) < 1 →
    ∀ h ∈ V, ∃ a : K₁, V.valuation (h - algebraMap K₁ K a) < 1

def ReductionValuationExists : Prop := ∀ (L K : Type) [Field L] [Field K] (O : ValuationSubring L) (g : ℕ) (D : SaturatedFiltration O g)
  [Algebra (D.map O.subtype).ring K] [IsFractionRing (D.map O.subtype).ring K], D.IsStandard →
  ∃ (V : ValuationSubring K) (red : V →+* (ResidueField O)⸨X⸩), (∀ h, red h = 0 ↔ V.valuation (h : K) < 1) ∧
    ∀ y : (D.map O.subtype).ring, (algebraMap _ K y ∈ V ↔ SupportedIn O y.1) ∧
      (∀ y₀ ∈ D.ring, y₀.map O.subtype = y.1 → ∃ h : V, (h : K) = algebraMap _ K y ∧ red h = y₀.map (residue O)) ∧
      (y ≠ 0 → ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y.1 = a • y₀.map O.subtype)

def ResiduePowersOfSmallCoordinates : Prop := ∀ (L : Type) [Field L] (O : ValuationSubring L) (g : ℕ) (D : SaturatedFiltration O g) (D' : SaturatedFiltration L g)
  (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩), 0 < g → IsUnit (small g : O) → D.IsStandard → D'.IsStandard → D'.MatchedGenerated → (D.map O.subtype).EquivariantBasisChanges D' 1 Φ →
    (∀ p ∈ scalingBox g, O.valuation (D'.c p.1 p.2) < 1) → (D.map (residue O)).errorSubspace

def AuxiliaryEstimate : Prop := ∀ g S₀ Q co cell, 0 < g → MarkedSystemPresentation g S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ C : SaturatedFiltration L g, C.IsForm2 S₀ → (Q.IsPoint2 (C.coordValue3 co) ↔ C.DetectsGeometricGoodReduction fun _ : Unit => 1) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, C.coordValue3 co p ∈ S) → ∃ C₀ : SaturatedFiltration S g, C₀.IsForm2 S₀ ∧ C₀.map S.subtype = C) ∧
    (Q.IsSplitAlong (C.coordValue3 co) → ∃ (r : ℕ) (C' : Fin r → SaturatedFiltration L g), C.IsCompleteSectionFamily C')) ∧
  (∀ C C' : SaturatedFiltration L g, C.IsStandard → C'.IsStandard → C.MatchedGenerated → C'.MatchedGenerated → C.order_nonpos_and_gap_encard_eq = C'.order_nonpos_and_gap_encard_eq → C.coordValue3 co = C'.coordValue3 co → C = C') ∧
  ∀ (O : ValuationSubring L) (D : SaturatedFiltration L g) S, IsUnit (small g : O) → D.IsStandard → D.MatchedGenerated → D.order_nonpos_and_gap_encard_eq = cell S →
    (∀ p, D.coordValue3 co p ∈ O) → ∃ D₀ : SaturatedFiltration O g, D₀.IsStandard ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (MvPolynomial.aeval (D.coordValue3 co) (Q.δ S l)) = 1) ↔ D₀.DetectsGeometricGoodReduction fun _ : Unit => 1)

def ScaleStepCompatibility : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C D : SaturatedFiltration R g), 0 < g → C.IsStandard →
  (∀ (μ : Rˣ) C' D' S b, C.IsWeightedScaling μ C' → D.IsWeightedScaling μ D' → C.IsGlobalSection S b D → ∃ b', C'.IsGlobalSection S b' D') ∧
  (∀ μ Φ, D.IsStandard → C.EquivariantBasisChanges D μ Φ → (C.DetectsGeometricGoodReduction fun _ : Unit => 1) → D.DetectsGeometricGoodReduction fun _ : Unit => 1) ∧
  ((C.DetectsGeometricGoodReduction fun _ : Unit => 1) → ∀ (L : Type) [Field L] (ρ : R →+* L), ¬ (C.map ρ).errorSubspace)

def GenusSystemBoxEstimates : Prop := ForAllMarkedSystems System.BoxEstimates

def LocalReductionExists : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (w : FinitePlace F) (O : Subring F), (∀ a, a ∈ O ↔ w a ≤ 1) → ∀ v ∈ ArithmeticModel.four_point_height_bound E {w},
  ∃ (O' K' L : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (_ : Field K') (_ : Algebra O' K') (_ : IsFractionRing O' K') (_ : Field L)
    (ρ : O →+* O') (ρ' : F →+* K') (τ : K' →+* L) (ι : E →+* L), (algebraMap O' K').comp ρ = ρ'.comp O.subtype ∧
      τ.comp ρ' = ι.comp (algebraMap F E) ∧ ∀ (a : E) (b : K'), ι a = τ b →
        (v a ≤ 1 ↔ b ∈ (algebraMap O' K').range) ∧ ∃ c : F, v a = v (algebraMap F E c)

def SystemGoodReductionOfLocalModels : Prop := ∀ g S₀ Q co cell, 0 < g → MarkedSystemPresentation g S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (C : SaturatedFiltration F g) (S : Set (FinitePlace F)), C.IsForm2 S₀ → (∀ w ∉ S, ∃ (O : Subring F) (D : SaturatedFiltration O g) (μ : Fˣ)
    (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.IsStandard ∧ D.DetectsGeometricGoodReduction (fun _ : Unit => 1) ∧ C.EquivariantBasisChanges (D.map O.subtype) μ Ψ) →
    Q.HasGoodReductionOutside (C.coordValue3 co) S

def CurvePullbackWeightVanishing : Prop := ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (U : BranchedDomain X n)
  (V : BranchedDomain Y 1) (ι : Y → X) (A : TowerConstants2 X) (ψ θ : X → ℝ), U.IsFiniteCover → V.IsFiniteCover → ContinuousOn ι V.Ω →
  Set.MapsTo ι V.Ω U.Ω → (∀ i, V.IsRegularFunction fun y => U.p (ι y) i) → U.IsAdmissibleFunction ψ → U.IsAdmissibleFunction θ → U.Le 0 θ → A.MonodromyTranslatesByGrowth U ψ →
  A.TrivialMonodromyIffZeroSlope U θ → V.Le (θ ∘ ι) 0 → V.Le (ψ ∘ ι) 0 ∧ V.Le 0 (ψ ∘ ι)

def MarkedHeightReductionInputs : Prop := GenusSystemBoxEstimates ∧ MarkedHeightFromSystemHeights ∧ WeightedFormFromModelEstimates ∧ PointHeightFromSystemBounds

end ArithmeticCore.MilnorWood2.Genus2
