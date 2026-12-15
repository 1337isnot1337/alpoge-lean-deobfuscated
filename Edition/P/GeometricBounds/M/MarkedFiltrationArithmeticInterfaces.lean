/- Reading edition
Specifies marked coordinate equations, discriminant tests, changes of basis and local
integral models, and collects the arithmetic assumptions needed for marked height bounds.
-/

import P.GeometricBounds.M.MarkedFiltrationHeightBoundFramework
import P.GeometricBounds.E.EffectiveFiltrationPolynomialSystems
import P.GeometricBounds.V.ValuationCriteriaAndGenusReduction

noncomputable section

open MvPolynomial NumberField IsLocalRing ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds
open Cone Genus2

abbrev PointedFiltration.IsGeometricallyGood {R : Type} [CommRing R] {g n : ℕ} (M : PointedFiltration R g n) : Prop := M.DetectsGeometricGoodReduction fun _ : Unit => 1

def PointDescentOfIntegralMonicPoleValue : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g a : ℕ) (D : SaturatedFiltration O g) (p : ℕ → K) (y : O⸨X⸩), D.IsStandard → IsPoint2 (D.map (algebraMap O K)) p →
  0 < a → y ∈ D.ring → IsMonicPole a y → nonpositiveCoeffPairing p (y.map (algebraMap O K)) ∈ (algebraMap O K).range →
    ∃ p₀, IsPoint2 D p₀ ∧ algebraMap O K ∘ p₀ = p

def PointRecurrenceAndUniqueness : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g) (p : ℕ → R), 0 < g → C.IsStandard →
  (IsPoint2 C p ↔ p 0 = 1 ∧ (∀ j ∈ C.order_nonpos_and_gap_encard_eq, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = nonpositiveCoeffPairing p (C.f a * C.f b)) ∧
  ∀ (C₀ : SaturatedFiltration R g) μ Φ p', C₀.IsStandard → C₀.EquivariantBasisChanges C μ Φ → (∀ j ∈ C.order_nonpos_and_gap_encard_eq, p j = 0 ∧ p' j = 0) →
    (∀ l ≤ 4 * g + 1, nonpositiveCoeffPairing p (Φ (C₀.f l)) = nonpositiveCoeffPairing p' (Φ (C₀.f l))) → ∀ j ≤ 4 * g + 1, p j = p' j

def MarkedBasisChangeProperties : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (M : PointedFiltration R g n), 0 < g → M.IsStandard → M.EquivariantBasisChanges M 1 AlgEquiv.refl ∧
  (∀ μ : Rˣ, ∃ M' Φ, M'.IsStandard ∧ M.IsWeightedScaling μ M' ∧ M.EquivariantBasisChanges M' μ Φ ∧ ∀ S, M.IsForm2 S → M'.IsForm2 S) ∧
  (∀ μ M' M'', M.IsWeightedScaling μ M' → M.IsWeightedScaling μ M'' → M' = M'') ∧
  (∀ D μ Φ, D.IsStandard → M.EquivariantBasisChanges D μ Φ → D.EquivariantBasisChanges M μ⁻¹ Φ.symm ∧ (M.IsGeometricallyGood → D.IsGeometricallyGood) ∧ (M.errorSubspace → D.errorSubspace) ∧
    ∀ D' ν Ψ, D'.IsStandard → D.EquivariantBasisChanges D' ν Ψ → M.EquivariantBasisChanges D' (μ * ν) (Φ.trans Ψ)) ∧
  (∀ μ M' D D' S b, M.IsWeightedScaling μ M' → D.IsWeightedScaling μ D' → M.IsGlobalSection S b D → ∃ b', M'.IsGlobalSection S b' D') ∧
  (IsUnit (small g : R) → ∀ S b C', M.toSaturatedFiltration.IsGlobalSection S b C' → ∃! p, M.IsGlobalSection S b ⟨C', p⟩) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (M.map ρ).IsStandard ∧ (∀ S b D, M.IsGlobalSection S b D → (M.map ρ).IsGlobalSection S (ρ ∘ b) (D.map ρ)) ∧
    ∀ D μ Φ, D.IsStandard → M.EquivariantBasisChanges D μ Φ → ∃ Φ', (M.map ρ).EquivariantBasisChanges (D.map ρ) (Units.map (ρ : R →* R') μ) Φ'

def IntegralSectionAfterScaling : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] (g n : ℕ) (M : PointedFiltration K g n) (M' : ι → PointedFiltration K g n) (D : PointedFiltration O g n) (μ : Kˣ)
  (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g → IsUnit (small g : O) → M.IsStandard → M.IsCompleteSectionFamily M' → D.IsStandard →
  M.EquivariantBasisChanges (D.map (algebraMap O K)) μ Φ → ∃ (a : ι) (D' : PointedFiltration O g n) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.IsStandard ∧
    (M' a).IsWeightedScaling μ (D'.map (algebraMap O K)) ∧ D.EquivariantBasisChanges D' 1 Ψ

def BoundedPointEquations : Prop := ForAllGenusCoordinateBoxes fun g {N} S co => ∃ E : Fin (genusBound2 g) → MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ,
  (∀ i, Bounded2 (genusBound2 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (C : SaturatedFiltration L g) (v : Fin (4 * g + 2) → L),
    C.IsForm2 S → ((∀ i, aeval (Sum.elim (C.coordValue3 co) v) (E i) = 0) ↔ ∃ p, IsPoint2 C p ∧ ∀ j, p j.1 = v j)

def BoundedTransformedCoeffPolynomials : Prop := ForAllGenusCoordinateBoxes fun g {N} S co => ∃ (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin N ⊕ Fin (2 * g)) ℤ),
  small g ^ e ≤ 2 ^ genusBound2 g ∧ (∀ l j, Bounded2 (genusBound2 g) (T l j)) ∧ ∀ (L R : Type) [Field L] [CharZero L] [CommRing R]
    (ρ : L →+* R) (C : SaturatedFiltration L g) (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), C.IsForm2 S → IsLeadingScaledAuto 1 Φ →
    Φ ((C.map ρ).subst_computed_inputs b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ l ≤ 4 * g + 1, ∀ j,
      aeval (Sum.elim (ρ ∘ C.coordValue3 co) b) (T l j) = small g ^ e * (Φ ((C.map ρ).f l)).coeff (-(j : ℤ))

def markedPresentationBound (g n : ℕ) : ℕ := ex^[3] (genusBound2 (g + n))

def ForAllMarkedCoordinateBoxes (P : ∀ (g n : ℕ) {N : ℕ}, Finset ℕ → (Fin N → PointedFiltrationCoord n) → Prop) : Prop :=
  ∀ (g n N : ℕ) (S : Finset ℕ) (co : Fin N → PointedFiltrationCoord n), 0 < g → IsGapSet g S → Function.Injective co →
    Set.range co = coordinateBox g n → P g n S co

def BoundedMarkedFormEquations : Prop := ForAllMarkedCoordinateBoxes fun g n {N} S co => ∃ E : Fin (markedPresentationBound g n) → MvPolynomial (Fin N) ℤ,
  (∀ i, Bounded2 (markedPresentationBound g n) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ M : PointedFiltration L g n, M.IsForm2 S ∧ M.coordinate9 ∘ co = x

def BoundedMarkedDiscriminants : Prop := ForAllMarkedCoordinateBoxes fun g n {N} S co => ∃ δ : Fin (markedPresentationBound g n) → MvPolynomial (Fin N) ℤ,
  (∀ l, Bounded2 (markedPresentationBound g n) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : PointedFiltration R g n), IsUnit (small g : R) → D.IsStandard →
    D.MatchedGenerated → D.order_nonpos_and_gap_encard_eq = S → D.DetectsGeometricGoodReduction fun l => aeval (D.coordinate9 ∘ co) (δ l)

def BoundedMarkedSectionEquations : Prop := ForAllMarkedCoordinateBoxes fun g n {N} S₀ co => ∀ S, IsGapSet g S →
  ∃ P : Fin (markedPresentationBound g n) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, Bounded2 (markedPresentationBound g n) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : PointedFiltration L g n), M.IsForm2 S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (M.map ρ).IsGlobalSection S b D ∧ D.coordinate9 ∘ co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.coordinate9 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

def ValuationSubringModelDescent : Prop := ∀ g n S₀ Q co cell, 0 < g → MarkedSystemPresentation g n S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ M : PointedFiltration L g n, M.IsForm2 S₀ → (Q.IsPoint2 (M.coordinate9 ∘ co) ↔ M.IsGeometricallyGood) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, M.coordinate9 (co p) ∈ S) →
      ∃ M₀ : PointedFiltration S g n, M₀.IsForm2 S₀ ∧ M₀.map S.subtype = M) ∧
    (Q.IsSplitAlong (M.coordinate9 ∘ co) → ∃ (r : ℕ) (M' : Fin r → PointedFiltration L g n), M.IsCompleteSectionFamily M')) ∧
  (∀ M M' : PointedFiltration L g n, M.IsStandard → M'.IsStandard → M.MatchedGenerated → M'.MatchedGenerated → M.order_nonpos_and_gap_encard_eq = M'.order_nonpos_and_gap_encard_eq →
    M.coordinate9 ∘ co = M'.coordinate9 ∘ co → M = M') ∧
  ∀ (O : ValuationSubring L) (D : PointedFiltration L g n) S, IsUnit (small g : O) → D.IsStandard → D.MatchedGenerated → D.order_nonpos_and_gap_encard_eq = cell S →
    (∀ p, D.coordinate9 (co p) ∈ O) → ∃ D₀ : PointedFiltration O g n, D₀.IsStandard ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (aeval (D.coordinate9 ∘ co) (Q.δ S l)) = 1) ↔ D₀.IsGeometricallyGood)

def MarkedSystemBoxEstimates : Prop := ForAllMarkedSystems System.BoxEstimates

def HasGoodModelAt2 {F : Type} [Field F] [NumberField F] {g n : ℕ} (M : PointedFiltration F g n) (w : FinitePlace F) : Prop :=
  ∃ (O : Subring F) (D : PointedFiltration O g n) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.IsStandard ∧ D.IsGeometricallyGood ∧
    M.EquivariantBasisChanges (D.map O.subtype) μ Ψ

def SystemConditionOfGoodModels : Prop := ∀ g n S₀ Q co cell, 0 < g → MarkedSystemPresentation g n S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (M : PointedFiltration F g n) (S : Set (FinitePlace F)), M.IsForm2 S₀ → (∀ w ∉ S, HasGoodModelAt2 M w) → Q.HasGoodReductionOutside (M.coordinate9 ∘ co) S

def MarkedModelFromAlgebraCharacters : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F),
  0 < g → IsPointedCurve2 g A → Function.Injective χ → ∃ M : PointedFiltration F g n, M.IsForm2 M.order_nonpos_and_gap_encard_eq ∧ M.IsGeometricallyGood ∧
    (∀ w : FinitePlace F, MarkedReduction2 g χ w.1 → HasGoodModelAt2 M w) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (D : PointedFiltration E g n) Ψ (μ : E) (v : AbsoluteValue E ℝ), D.IsStandard →
      (M.map (algebraMap F E)).EquivariantBasisChanges D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, IsPointedSmoothFormDisk g χ v ι μ

structure StepBoundInputs : Prop where
  additionLawsExistIff : BoxEstimates
  structureData4 : DiscAndPullbackCompatibility
  hFacts : ArithmeticModel.FinitePlaceFacts
  cells : LaurentFiltrations.CellDecomposition
  exists_dualising_not_nodal : MonomialLiftOfResiduePowers
  norm : PolynomialLiftAndDenominatorBounds
  rowSchedule : SeminormBoundRules
  saturated_of_lift_base : UniversalStandardFiltration
  root : MonomialNormalizationBound
  point : BoundedFormEquations
  discr : BoundedDiscriminantPolynomials
  form : BoundedBasisChangeEquations
  maximal : ResiduePowersOfSmallCoordinates
  scale : Genus2.ScaleStepCompatibility
  fieldBounds : LocalReductionExists
  bounded : CurvePullbackWeightVanishing

def MarkedHeightReductionInputs : Prop := PointEvaluationProperties2 ∧ MarkedBasisChangeProperties ∧ MarkedSectionAndScalingProperties ∧ ValuationSubringModelDescent ∧ ExistsBoundedSystem ∧ MarkedSystemBoxEstimates ∧ MarkedHeightFromSystemHeights ∧
  WeightedFormFromModelEstimates ∧ UniformMarkedHeightAssembly ∧ UnmarkedHeightFromMarkedHeight

end ArithmeticCore.MilnorWood2.StepBounds
