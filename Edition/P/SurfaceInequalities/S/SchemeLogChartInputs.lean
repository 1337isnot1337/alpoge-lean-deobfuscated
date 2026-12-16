/- Reading edition
Defines the scheme-theoretic inputs about integral models of curves, log charts with
derivations, adapted bases, pluriform spaces and trace mass bounds, together with the
implications assembling them.
-/

import P.SurfaceInequalities.A.ArithmeticCurveFramesAndVolumeBounds
import P.Curves.N.NodalFamiliesAndRelativeHeightBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

set_option linter.unusedVariables false

structure SchemeInputs : Prop where
  curveFieldComparison : CurveFunctionFieldComparison
  centre : SmoothCurveData.orthogonalCore
  sections : RegularFunctionsAndAffineCenters
  integrality : GenericFiberOpenAndFunctionField
  smoothRelativeDimension : SmoothModelRelativeDimensionOne
  baseData13 : CurveValuationProperties
  baseChange7 : CurveFunctionFieldBaseChange
  basicInput : CurveMassEqEmbeddingMass
  step9 : MassChangeOfParameter
  powers : PluriformBasis
  local_parameter_exists : LocalPluriformParameterExistence
  separable2 : SeparatingDifferentialBasis
  standard : IntegralClosureChartProperties
  span_mem : DedekindOverringProperties
  familyData : FunctionFieldBaseChangeProperties
  commonExt : CommonExtension
  rank : WeightedCopyFamily.IndependentDerivationsAtDualisingZero
  cramer : WeightedCopyFamily.BoundedLinearSystemSolution
  derivationExists : WeightedCopyFamily.StandardSmoothDualisingDerivation
  jacobianGen : WeightedCopyFamily.JacobianIdealSelfGenerated

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def IsCompatible6 (W : ValuationSubring K) : Prop := ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ O

structure IsLogChart (B : Subalgebra O K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType O B
  is_fraction_ring_of_adjoin_eq_top2 : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)
  stability_of_bounds : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, SmoothCurveData.Over F W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : O, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, SmoothCurveData.Over F W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def Vanishes (h : Fin n → K) : Prop :=
  ∀ W, IsCompatible6 O W → (∀ b ∈ B (ch W), d b / θ (ch W) ∈ W.nonunits) → h (ch W) ∈ W.nonunits

structure IsEtaleAtlas (ν : ℕ) : Prop where
  patch : ∀ i, IsLogChart O d (B i) (θ i)
  cover : ∀ W, IsCompatible6 O W → (B (ch W) : Set K) ⊆ W
  count : ∀ h : Fin (ν + 1) → Fin n → K, (∀ k i, h k i ∈ B i) →
    ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ Vanishes O d B θ ch (∑ k, a k • h k)

def IsRegular3 (w : ℕ) (φ : K) : Prop :=
  ∀ W : ValuationSubring K, SmoothCurveData.Over F W → ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ w

def IsSectionBasis (w : ℕ) {N : ℕ} (G : Fin N → K) : Prop := LinearIndependent F G ∧
  (∀ φ, IsRegular3 d w φ ↔ φ ∈ Submodule.span F (.range G)) ∧
    ∀ a : Fin N → F, (∀ j, a j ∈ O) ↔ ∀ i, (∑ j, a j • G j) / θ i ^ w ∈ B i

end

def forAllLocalDerivations (p : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ValuationSubring F),
    Derivation F K K → Prop) : Prop := ForAllNumberFieldFunctionFields fun F K _ _ _ _ => ∀ (O : ValuationSubring F) (d : Derivation F K K),
  O ≠ ⊤ → d ≠ 0 → p O d

def forAllDescendedFrames (p : ∀ {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F Qbar]
    [Algebra K₀ K] [Algebra Qbar K] (_ : Frame Qbar K), Derivation F K₀ K₀ → Prop) : Prop :=
  ForAllNumberFieldFunctionFields fun F K₀ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra F Qbar] [Algebra K₀ K] [Algebra Qbar K] [Algebra F K]
    [IsScalarTower F K₀ K] [IsScalarTower F Qbar K] [IsCurveFunctionField Qbar K] (X : Frame Qbar K) (d : Derivation F K₀ K₀),
    adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤ → X.x ∈ Set.range (algebraMap K₀ K) →
    (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) → p X d

def NumberFieldValuationRingProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ →
  IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O)

def DerivationQuotientInValuation : Prop := ∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] (δ : Derivation A B B)
  (φ : B →+* K), Algebra.FiniteType A B → IsNodal2 δ → (∃ b, φ (δ b) ≠ 0) → Function.Injective φ →
    ∀ W : ValuationSubring K, (∀ b, φ b ∈ W) → ∃ u, φ u ≠ 0 ∧ φ (δ u) ≠ 0 ∧ φ u / φ (δ u) ∈ W

def SmoothPrimeHasDerivation : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  IsDualising2 δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime], Algebra.FormallySmooth A (Localization.AtPrime p) → ∃ b, δ b ∉ p

def BoundedPointsLinearDependence : Prop := ∀ (κ Y : Type) [Field κ] [PerfectField κ] (k : Y → Type) [∀ y, Field (k y)]
  [∀ y, Algebra κ (k y)] (ν : ℕ), (∀ (Ω : Type) [Field Ω] [Algebra κ Ω], ENat.card (Σ y, k y →ₐ[κ] Ω) ≤ ν) →
    ∀ h : Fin (ν + 1) → ∀ y, k y, ¬LinearIndependent κ h

def UniformCoordinateDenominator : Prop := forAllLocalDerivations fun {F K} _ _ _ _ O d => ∀ B θ, IsLogChart O d B θ →
  (∃ W : ValuationSubring K, IsCompatible6 O W ∧ (B : Set K) ⊆ W) →
  ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ c : F, c ≠ 0 ∧ ∀ a : Fin N → F, ∑ j, a j • h j ∈ B →
    ∀ j, c * a j ∈ O

def SectionLatticeExistence : Prop := forAllLocalDerivations fun {F K} _ _ _ _ O d => ∀ (n ν : ℕ) (B : Fin n → _) θ ch, IsEtaleAtlas O d B θ ch ν →
  ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e → (∀ φ, IsRegular3 d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ G : Fin N → K, IsSectionBasis O d B θ w G

def ExistsInvertibleMatrixWithTailRows : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (N ν : ℕ) (Λ : Submodule O (Fin N → O)),
  (∀ h : Fin (ν + 1) → Fin N → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ ∑ k, a k • h k ∈ Λ) →
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ j : Fin N, ν ≤ j → γ j ∈ Λ

def ExistsValuationAtMinimalPrime : Prop := ∀ (K : Type) [Field K] (B : Subring K) (π : B) (p : Ideal B), IsNoetherianRing B →
  IsFractionRing B K → π ≠ 0 → (Ideal.span {π}).IsRadical → p ∈ (Ideal.span {π}).minimalPrimes →
    ∃ W : ValuationSubring K, (∀ f, f ∈ W ↔ ∃ a s : B, s ∉ p ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p) ∧
      (∀ f : K, f ≠ 0 → ∃ k : ℤ, W.valuation (f / (π : K) ^ k) = 1) ∧ IsCoatom W

def Closed2 : Prop := forAllLocalDerivations fun {_ K} _ _ _ _ O d => ∀ B θ, IsLogChart O d B θ → ∃ T : Finset (ValuationSubring K),
  ∀ W ∉ T, IsCompatible6 O W → (B : Set K) ⊆ W → ∀ b ∈ B, ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits

def GenericFiberIdentification : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F) (O : ValuationSubring F) [IsDiscreteValuationRing O]
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants2 t a) = algebraMap F C.field a) ∧ (∀ x f, e f ∈ localRing2 x ↔ f ∈ localRing2 (i x)) ∧
      ∀ y, (∀ a : O, (constants2 t a)⁻¹ ∈ localRing2 y) → y ∈ Set.range i

def AffineChartIntegralityModel : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [LocallyOfFiniteType t]
  (i : C.X ⟶ 𝒳) (e : 𝒳.functionField ≃+* C.field) (U : 𝒳.Opens), GeometricallyReduced t →
  (∀ a : O, e (constants2 t a) = algebraMap F C.field a) → (∀ x f, e f ∈ localRing2 x ↔ f ∈ localRing2 (i x)) →
  (∀ y, (∀ a : O, (constants2 t a)⁻¹ ∈ localRing2 y) → y ∈ Set.range i) → IsAffineOpen U → genericPoint 𝒳 ∈ U →
    ∃ B : Subalgebra O C.field, (B : Set C.field) = e '' regularFunctions U ∧ Algebra.FiniteType O B ∧
      IsFractionRing B C.field ∧ (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) ∧
      (∀ h, (∀ W : ValuationSubring C.field, SmoothCurveData.Over F W → (B : Set C.field) ⊆ W → h ∈ W) →
        ∃ c : O, c ≠ 0 ∧ c • h ∈ B) ∧ ∀ W : ValuationSubring C.field, SmoothCurveData.Over F W → (B : Set C.field) ⊆ W →
          ∀ z ∈ W, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ W ∧ s * z ∈ B

def SmoothChartsGiveLogCharts : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants2 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, IsNodalChart2 t U θ → ∃ B θ', IsLogChart O d B θ' ∧ (B : Set C.field) = e '' regularFunctions U ∧
        ∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ regularFunctions U, IsUnitAt2 y (e.symm (d (e b) / θ'))

def EtaleAtlasExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (O : ValuationSubring F) (ν : ℕ)
  (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → HasBoundedNodalModel C O ν →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), IsEtaleAtlas O d B θ ch ν

def GoodReductionHasModel : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (O : ValuationSubring F), O ≠ ⊤ →
  C.HasGoodReduction2 O → HasBoundedNodalModel C O 0

def TranscendentalDerivationPluriforms : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (t : C.field), Transcendental F t →
  ∃ d : Derivation F C.field C.field, d t = 1 ∧ (∀ u, D F _ u = d u • D F _ t) ∧
    (∀ (m : ℕ) φ, φ • power2 F m (D F _ t) ∈ C.pluriforms2 ∅ m ↔ IsRegular3 d m φ) ∧ (∀ φ, φ • D F _ t ∈ C.forms2 ↔ IsRegular3 d 1 φ) ∧
    ∀ (m : ℕ) φ v, IsLogarithmic2 (φ • power2 F m (D F _ t)) v → ∀ W : ValuationSubring C.field,
      (∀ a, algebraMap F _ a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def GaloisDescentProperties : Prop := forAllDescendedFrames fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => (∃ ρ : (Qbar ≃ₐ[F] Qbar) →* (K ≃+* K),
    (∀ γ c, ρ γ (algebraMap Qbar K c) = algebraMap Qbar K (γ c)) ∧ ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a) ∧
  (∀ φ : K, (∀ j : K ≃+* K, (∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) → j φ = φ) →
    φ ∈ Set.range (algebraMap K₀ K)) ∧
  ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → LinearIndependent Qbar (algebraMap K₀ K ∘ e)

def PluriformMembershipTransfer : Prop := forAllDescendedFrames fun {_ K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (w : ℕ) φ,
  IsRegular3 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0

def PluriformSpaceDimensions : Prop := forAllDescendedFrames fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ w : ℕ,
  X.R w 0 = Submodule.span Qbar (algebraMap K₀ K '' {φ | IsRegular3 d w φ}) ∧ finrank Qbar (X.R 1 0) = genus2 Qbar K ∧
    (2 ≤ w → 2 ≤ genus2 Qbar K → ∃ e : Fin (dim (genus2 Qbar K) w) → K₀, LinearIndependent F e ∧
      ∀ φ, IsRegular3 d w φ ↔ φ ∈ Submodule.span F (.range e))

def ValuationExtensionExists2 : Prop := ∀ (K : Type) [Field K] [Algebra Qbar K] (K' : Subfield K) (W : ValuationSubring K')
  (v : AbsoluteValue Qbar ℝ), adjoin Qbar (K' : Set K) = ⊤ → IsNonarchimedean v →
  (∀ a h, (⟨algebraMap Qbar K a, h⟩ : K') ∈ W ↔ v a ≤ 1) → ∃ V, LiesOverAbsoluteValue V v ∧ ∀ f : K', (f : K) ∈ V ↔ f ∈ W

def AdaptedBasisLocalIntegrality : Prop := forAllDescendedFrames fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F) (n : ℕ) (B : Fin n → _) θ,
  O ≠ ⊤ → (∀ i, IsLogChart O d (B i) (θ i)) → ∀ (w N : ℕ) (G : Fin N → K₀), IsSectionBasis O d B θ w G →
  ∀ v : AbsoluteValue Qbar ℝ, (∀ a : F, v (up a) ≤ 1 ↔ a ∈ O) → ∀ (a : Fin N → Qbar) (U : Finset K), (∀ j, v (a j) ≤ 1) →
    (∃ j, v (a j) = 1) → ∃ V, LiesOverAbsoluteValue V v ∧ ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • algebraMap K₀ K (G j) ∈ V

def LocalChartsGiveModelData : Prop := forAllDescendedFrames fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : GaloisEquivariantPlaneModel F K n') (l : FinitePlace F)
  (O : ValuationSubring F) (n ν : ℕ) (B : Fin n → _) θ ch, 2 ≤ genus2 Qbar K → (∀ a, a ∈ O ↔ l a ≤ 1) →
  (∀ y, C.IsDefinedOver F y ↔ y ∈ Set.range (algebraMap K₀ K)) → IsEtaleAtlas O d B θ ch ν → ExistsAdaptedRationalGenerators C X (genus2 Qbar K) l ν

def TraceIntegralMassBound : Prop := forAllDescendedFrames fun {F K₀ K} _ _ _ _ _ _ _ _ X _ => ∀ (σ : Qbar →+* ℂ) (m i : ℕ) (φ t : K₀)
  (q p : Polynomial Qbar), 2 ≤ m → 0 < i → algebraMap K₀ K t = X.x → Polynomial.aeval (AdjoinSimple.gen Qbar X.x) p =
    Algebra.trace Qbar⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      embeddingMass (σ.comp (algebraMap F Qbar)) m φ t

def MassBoundGivesUnitTrace : Prop := forAllDescendedFrames fun {E K₁ K} _ _ _ _ _ _ _ _ X _ => ∀ (F : Type) [Field F] [Algebra F Qbar] (n : ℕ)
  (C : GaloisEquivariantPlaneModel F K n) (σ : Qbar →+* ℂ) (m : ℕ) (φ t : K₁), 2 ≤ m → algebraMap K₁ K t = X.x →
  (∀ y, C.IsDefinedOver F y → y ∈ Set.range (algebraMap K₁ K)) → embeddingMass (σ.comp (algebraMap E Qbar)) m φ t ≤ 1 →
    HasUnitTraceIntegralBound C X σ m (algebraMap K₁ K φ)

def PlanePresentationHeightModel : Prop := forAllDescendedFrames fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (z : Fin 2 → K₀)
  (G : MvPolynomial (Fin 2) F), IsBoundedPlanePresentation n z G →
  ∃ C : GaloisEquivariantPlaneModel F K n, finrank ℚ F * C.H ≤ coefficientHeightSum3 G ∧ 0 ≤ C.H ∧ (∀ y, C.IsDefinedOver F y ↔ y ∈ Set.range (algebraMap K₀ K)) ∧
    ∀ (E : Type) [Field E] [Algebra E Qbar], ∀ y ∈ Subfield.closure
      (Set.range (algebraMap K₀ K) ∪ Set.range fun a : E => algebraMap Qbar K (up a)), C.IsDefinedOver E y

def PluriformParameterChange : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurveData E) (m : ℕ) (t t' : C.field), 0 < m →
  Transcendental E t → Transcendental E t' → ∃ c : C.field, c ≠ 0 ∧ ∀ s,
    s • power2 E m (D E _ t) = (s * c) • power2 E m (D E _ t') ∧ ∀ σ, C.mass2 σ m s t = embeddingMass σ m (s * c) t'

def ExistsCompatibleCommonFrame : Prop := ∀ (F E K₀ K₁ : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K₀] [Field K₁]
  [Algebra F E] [Algebra F K₀] [Algebra E K₁] (i : K₀ →+* K₁) (t : K₀) (d₀ : Derivation F K₀ K₀)
  (d₁ : Derivation E K₁ K₁), IsFunctionField2 F K₀ → IsFunctionField2 E K₁ →
  (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) → adjoin E (Set.range i) = ⊤ → d₀ t = 1 →
  d₁ (i t) = 1 → ∃ (K : Type) (_ : Field K) (_ : Algebra F Qbar) (_ : Algebra E Qbar) (_ : Algebra Qbar K)
    (_ : Algebra K₀ K) (_ : Algebra K₁ K) (_ : Algebra F K) (_ : Algebra E K) (_ : IsScalarTower F K₀ K)
    (_ : IsScalarTower F Qbar K) (_ : IsScalarTower E K₁ K) (_ : IsScalarTower E Qbar K) (_ : IsCurveFunctionField Qbar K)
    (X : Frame Qbar K), (∀ a : F, up (algebraMap F E a) = up a) ∧ (∀ a, algebraMap K₁ K (i a) = algebraMap K₀ K a) ∧
      adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤ ∧ X.x = algebraMap K₀ K t ∧
      (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d₀ a)) ∧ ∀ a, X.D (algebraMap K₁ K a) = algebraMap K₁ K (d₁ a)

def DvrFiniteResidueStatement : Prop := NumberFieldValuationRingProperties
def DerivationQuotientReduction : Prop := SchemeInputs → DerivationQuotientInValuation
def SmoothPrimeReduction : Prop := SchemeInputs → SmoothPrimeHasDerivation
def LinearDependenceStatement : Prop := BoundedPointsLinearDependence
def CoordinateDenominatorOfInputs : Prop := SchemeInputs → NumberFieldValuationRingProperties → UniformCoordinateDenominator
def ScaledPeriodsOfCompletionBounds : Prop := NumberFieldValuationRingProperties → UniformCoordinateDenominator → SectionLatticeExistence
def AdaptedBasisStatement : Prop := ExistsInvertibleMatrixWithTailRows
def MinimalPrimeValuationStatement : Prop := ExistsValuationAtMinimalPrime
def ClosedOfValuationInputs : Prop := NumberFieldValuationRingProperties → ExistsValuationAtMinimalPrime → Closed2
def ModelPointsStatement : Prop := GenericFiberIdentification
def AffineChartReduction : Prop := SchemeInputs → AffineChartIntegralityModel
def LogChartReduction : Prop := SchemeInputs → NumberFieldValuationRingProperties → DerivationQuotientInValuation → SmoothPrimeHasDerivation → GenericFiberIdentification → AffineChartIntegralityModel → SmoothChartsGiveLogCharts
def EtaleAtlasExistenceOfInputs : Prop := SchemeInputs → NumberFieldValuationRingProperties → BoundedPointsLinearDependence → SmoothChartsGiveLogCharts → EtaleAtlasExistence
def GoodReductionModelReduction : Prop := SchemeInputs → NumberFieldValuationRingProperties → GoodReductionHasModel
def TranscendentalPluriformReduction : Prop := SchemeInputs → TranscendentalDerivationPluriforms
def FrameDescentReduction : Prop := SchemeInputs → GaloisDescentProperties
def PluriformTransferReduction : Prop := FunctionFieldInputs → SchemeInputs → PluriformMembershipTransfer
def PluriformDimensionReduction : Prop := FunctionFieldInputs → GaloisDescentProperties → PluriformMembershipTransfer → PluriformSpaceDimensions
def ValuationExtensionStatement : Prop := ValuationExtensionExists2
def AdaptedIntegralityReduction : Prop := NumberFieldValuationRingProperties → ExistsValuationAtMinimalPrime → GaloisDescentProperties → ValuationExtensionExists2 → AdaptedBasisLocalIntegrality
def ModelDataReduction : Prop := NumberFieldValuationRingProperties → SectionLatticeExistence → ExistsInvertibleMatrixWithTailRows → Closed2 → PluriformSpaceDimensions → AdaptedBasisLocalIntegrality → LocalChartsGiveModelData
def TraceMassReduction : Prop := SchemeInputs → TraceIntegralMassBound
def UnitTraceReduction : Prop := FunctionFieldInputs → SchemeInputs → TraceIntegralMassBound → MassBoundGivesUnitTrace
def PlaneModelReduction3 : Prop := GaloisDescentProperties → PlanePresentationHeightModel
def ParameterChangeReduction : Prop := SchemeInputs → PluriformParameterChange
def CompatibleCommonFrameOfInputs : Prop := FunctionFieldInputs → SchemeInputs → ExistsCompatibleCommonFrame
def SchemeInputsAssembly : Prop := SchemeInputs → EtaleAtlasExistence → GoodReductionHasModel → TranscendentalDerivationPluriforms → GaloisDescentProperties → PluriformSpaceDimensions → LocalChartsGiveModelData → MassBoundGivesUnitTrace → PlanePresentationHeightModel →
  PluriformParameterChange → ExistsCompatibleCommonFrame → (∀ g, 2 ≤ g → UniformPlanePresentationBound g) → UniformPlaneHeightEstimate → UniformCurveHeightEstimate

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
