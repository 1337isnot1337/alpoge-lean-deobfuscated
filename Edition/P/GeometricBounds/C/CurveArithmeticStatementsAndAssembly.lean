/- Reading edition
Defines the radical extension, two place regularity, genus, reduction, height and
differential statements of the development, their reduction implications, and a final
theorem combining all of them into the coefficient and discriminant bounds.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly
import P.GeometricBounds.P.PointHeightCoefficientObstructions

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
namespace ArithmeticCore.MilnorWood2.Algebra3
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

section
variable {k K K' κ L M : Type} [Field k] [Field K] [Field K'] [Field κ] [Field L] [Algebra k K] [Algebra K K']
  [Algebra κ L] [AddCommGroup M] [Module K M]

def IsPureRadicalExtension (n : ℕ) (f : K) (w : K') : Prop := w ^ n = algebraMap K K' f ∧ K⟮w⟯ = ⊤ ∧ finrank K K' = n

def HasNoLowerEvenPowerRelation (n : ℕ) (f : K) : Prop := ∀ (d : ℕ) (h : K), 0 < d → d < n → h ^ (2 * n) ≠ f ^ (2 * d)

variable (κ) in
def IsDegreePreservingReduction (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (ρ : V →+* L) (φ : V) : Prop :=
  (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ ρ φ ∉ (algebraMap κ L).range ∧
      finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def IsRegularOffPair (i j : K →ₐ[k] k⸨X⸩) (h : K) : Prop := ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
  (∃ y ∈ P, (i y).order < 0) → (∃ y ∈ P, (j y).order < 0) → h ∈ P

def IsZeroPolePair (i j : K →ₐ[k] k⸨X⸩) (e : ℕ) (f : K) : Prop := (∃ t, (i t).order = 1) ∧ (∃ t, (j t).order = 1) ∧
  0 < e ∧ (i f).order = e ∧ (j f).order = -e ∧ IsRegularOffPair i j f ∧ IsRegularOffPair i j f⁻¹

def IsGeneratedLocalDifferential (O : ValuationSubring K) (D : K → M) (s : Set K) (η : M) : Prop :=
  η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O, u ∈ Subfield.closure s ∧ m = a • D u}

def quarticRationalFunction (t x y : K) : K := ((5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
  (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 - ((2 * t - 2) * x - 2 * t) * y) /
    ((t - 3) ^ 2 * x ^ 4)

def shiftedPowerAddOne (n : ℕ) : ℤ[X] := (X - 3) ^ n + 1
end

def ForAllFieldTowers2 (P : ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K'], Prop) :
    Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'], P k K K'

def GenusExistence : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K)
  (j : K →ₐ[k] k⸨X⸩), FiniteDimensional k⟮φ⟯ K → (∃ t, (j t).order = 1) → ∃ g, HasRiemannRochGenus k K g

def RadicalExtensionExistence : Prop := ∀ (K : Type) [Field K] (n : ℕ) (f : K), 0 < n → HasNoLowerEvenPowerRelation n f →
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (w : K'), IsPureRadicalExtension n f w

def RadicalEmbeddingLift : Prop := ForAllFieldTowers2 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f : K) (w : K') (j : K →ₐ[k] k⸨X⸩) (c : k),
  (n : k) ≠ 0 → IsPureRadicalExtension n f w → c ≠ 0 → (j f).order = 0 → (j f).coeff 0 = c ^ n → ∃ j' : K' →ₐ[k] k⸨X⸩,
    (∀ y, j' (algebraMap K K' y) = j y) ∧ (j' w).order = 0 ∧ (j' w).coeff 0 = c

def RootExpansionIntegralityCriterion : Prop := ForAllFieldTowers2 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f φ : K) (w : K') (a : Fin n → K), (n : k) ≠ 0 →
  IsPureRadicalExtension n f w → (IsIntegral (Algebra.adjoin k {algebraMap K K' φ}) (∑ i, a i • w ^ i.1) ↔
    ∀ i, IsIntegral (Algebra.adjoin k {φ}) (a i ^ n * f ^ i.1))

def TwoPlaceRiemannRoch : Prop := forAllLocalDerivations fun {k K} _ _ _ g j => ∀ i e f, IsZeroPolePair i j e f → ∀ α : ℤ, ∀ᶠ β : ℤ in atTop,
  ∀ W : Submodule k K, (∀ h, h ∈ W ↔ h = 0 ∨ IsRegularOffPair i j h ∧ -α ≤ (i h).order ∧ -β ≤ (j h).order) →
    FiniteDimensional k W ∧ (finrank k W : ℤ) + g = α + β + 1

def RootExtensionGenusFormula : Prop := ForAllFieldTowers2 fun k K K' _ _ _ _ _ _ => ∀ (g g' n e : ℕ) (f : K) (w : K') (i j : K →ₐ[k] k⸨X⸩),
  PerfectField k → (n : k) ≠ 0 → HasRiemannRochGenus k K g → IsZeroPolePair i j e f → IsPureRadicalExtension n f w → HasRiemannRochGenus k K' g' →
    g' + n.gcd e = n * g + 1

def CurveReductionExistence : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), (∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
    (G.map (Int.castRingHom κ)).Separable ∧ 0 < (G.map (Int.castRingHom κ)).natDegree) → w N = 1 →
  IsHyperellipticPresentation (G.map (Int.castRingHom F)) x y → ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ) (_ : Field L)
    (_ : Algebra κ L) (ρ : V →+* L) (hx : x ∈ V) (hy : y ∈ V), Finite κ ∧ (N : κ) ≠ 0 ∧ IsDegreePreservingReduction κ w.1 ρ ⟨x, hx⟩ ∧
      IsHyperellipticPresentation (G.map (Int.castRingHom κ)) (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩)

def RadicalReductionGenus : Prop := ForAllFieldTowers2 fun k K K' _ _ _ _ _ _ => ForAllFieldTowers2 fun κ L L' _ _ _ _ _ _ =>
  ∀ (v : AbsoluteValue k ℝ) (V : ValuationSubring K) (ρ : V →+* L) (φ f : V) (g n : ℕ) (w : K') (w' : L'), 0 < n →
    IsDegreePreservingReduction κ v ρ φ → IsPureRadicalExtension n f.1 w → IsPureRadicalExtension n (ρ f) w' → HasRiemannRochGenus κ L' g → HasGoodGenusReduction K' g v

def IsPluriformOfLocalDifferentials : Prop := forAllLocalDerivations fun {k K} _ _ _ _ j => ∀ η : k⸨X⸩, (∀ O : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ O) → η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O,
    m = j a * LaurentSeries.derivative k (j u)}) → IsPluriform2 1 (regularOff2 j) η

def LogDerivativeValuationBound : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (s : Set L) (η : L),
  IsGeneratedLocalDifferential O D s η → ∃ u ∈ Subfield.closure s, O.valuation η ≤ O.valuation (D u / u)

def RootCountingAreaBound : Prop := ∀ (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞), (∀ i, Ψ.coeff i = derivative (Φ.coeff i)) → Measurable h →
  ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧ Ψ.evalEval z T ≠ 0},
    h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z

def UnitMassDifferential : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩) (σ : k →+* ℂ), HasRiemannRochGenus k K g → IsLocalExpansionAt j x y a b → y ^ 2 = aeval x G →
    finrank k⟮x⟯ K ^ 2 * mass2 (p.map σ) (G.map σ) ≤ 1 → HasUnitMass2 1 (regularOff2 j) (j (aeval x p / y)) σ

def PolynomialMassScalingAndFiniteness : Prop := (∀ (c : ℂ) (p G : ℂ[X]), c ≠ 0 → mass2 (C c * p) G = ‖c‖ₑ ^ 2 * mass2 p G) ∧
  ∀ G : ℂ[X], G.Separable → 3 ≤ G.natDegree → mass2 1 G < ⊤

def UnitMassFormHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (η : InfinitePlace F → F⸨X⸩)
  (θ θ' : F⸨X⸩) (b c : F) (R : ℕ) (h : ℝ), b ≠ 0 → R ≠ 0 →
  (∀ v, IsPluriform2 1 A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 1 A (η v) σ) →
  IsPluriform2 1 A θ → IsPluriform2 1 A θ' → θ.coeff 0 = R / b → θ'.coeff 0 = R * c / b →
  (∀ v : FinitePlace F, (v c < 1 → IsIntegralForm2 1 A θ v.1) ∧ IsIntegralForm2 1 A θ' v.1) → FormsLe2 1 (extend2 A F) h →
    logHeight₁ c - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) ≤ h

def OrderNonnegAtMatchingValuation : Prop := ForAllSeparableHyperellipticModels fun {k K} _ _ _ _ x y => ∀ j a b, IsLocalExpansionAt j x y a b → ∀ P : ValuationSubring K,
  (∀ c, algebraMap k K c ∈ P) → P.valuation (x - algebraMap k K a) < 1 → P.valuation (y - algebraMap k K b) < 1 →
    ∀ z ∈ P, 0 ≤ (j z).order

def SexticReduction : Prop := ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] (t : κ) (x y : K),
  6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → IsHyperellipticPresentation (sexticFamily t) x y →
    (∃ i j : K →ₐ[κ] κ⸨X⸩, IsZeroPolePair i j 4 (quarticRationalFunction (algebraMap κ K t) x y) ∧
      ∀ h, IsRegularAwayFromCenter j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧ ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧
        (q (quarticRationalFunction (algebraMap κ K t) x y)).order = 0 ∧ (q (quarticRationalFunction (algebraMap κ K t) x y)).coeff 0 = 1

def SexticCoverPowerAndGenus : Prop := ForAllFieldTowers2 fun κ K K' _ _ _ _ _ _ => ∀ (n : ℕ) (t : κ) (x y : K), PerfectField κ →
  (n : κ) ≠ 0 → 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → IsHyperellipticPresentation (sexticFamily t) x y →
    HasNoLowerEvenPowerRelation n (quarticRationalFunction (algebraMap κ K t) x y) ∧
      ∀ w : K', IsPureRadicalExtension n (quarticRationalFunction (algebraMap κ K t) x y) w → HasRiemannRochGenus κ K' (2 * n + 1 - n.gcd 4)

def SexticCoverConstruction : Prop := ∀ (n t : ℕ) (a : ℚ), 0 < n → 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x y : K) (j : K →ₐ[ℚ] ℚ⸨X⸩) (b : ℚ), y ^ 2 = aeval x (sexticFamily (t : ℤ)) ∧
    IsLocalExpansionAt j x y a b ∧ finrank ℚ⟮x⟯ K = 2 * n ∧ HasRiemannRochGenus ℚ K (2 * n + 1 - n.gcd 4) ∧ ∀ w : FinitePlace ℚ,
      w (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1 → HasGoodGenusReduction K (2 * n + 1 - n.gcd 4) w.1

def SeparableReductionModulus : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
  (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * shiftedPowerAddOne n).map (Int.castRingHom κ)).Separable

def QuadraticTwistGenus : Prop := ForAllFieldTowers2 fun κ K K' _ _ _ _ _ _ => ∀ (G H : κ[X]) (x y : K), PerfectField κ → (2 : κ) ≠ 0 →
  (G * H).Separable → G.natDegree = 3 → 0 < H.natDegree → IsHyperellipticPresentation G x y → HasNoLowerEvenPowerRelation 2 (aeval x H) ∧
    ∀ (w : K') g, IsPureRadicalExtension 2 (aeval x H) w → HasRiemannRochGenus κ K' g → g = H.natDegree + 1

def OcticDifferentialIntegrality : Prop := ∀ n : ℕ, 0 < n → ∃ R : ℕ, R ≠ 0 ∧ ∀ (L M : Type) [Field L] [AddCommGroup M] [Module L M]
  (D : Derivation ℤ L M) (O : ValuationSubring L) (x y w : L), y * w ≠ 0 → y ^ 2 = x ^ 3 - 2 →
    w ^ 2 = aeval x (shiftedPowerAddOne n) → IsGeneratedLocalDifferential O D {x, y, w} ((R / y) • D x) ∧ IsGeneratedLocalDifferential O D {x, y, w} ((R / (y * w)) • D x)

def BiquadraticCurveGoodReduction : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (a b c : F), b ≠ 0 →
  c ≠ 0 → b ^ 2 = a ^ 3 - 2 → c ^ 2 = aeval a (shiftedPowerAddOne n) → ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x y w : K)
    (j : K →ₐ[F] F⸨X⸩), y ^ 2 = x ^ 3 - 2 ∧ w ^ 2 = aeval x (shiftedPowerAddOne n) ∧ IsLocalExpansionAt j x y a b ∧ IsLocalExpansionAt j x w a c ∧
      finrank F⟮x⟯ K = 4 ∧ HasRiemannRochGenus F K (n + 1) ∧ ∀ v : FinitePlace F, v N = 1 → HasGoodGenusReduction K (n + 1) v.1

def OcticHeightBound : Prop := ∀ (n r : ℕ) (α β B : ℝ), 0 < n → WeightedDifferentialHeightBound (n + 1) r α β B → ∃ s : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F), finrank ℚ F ≤ r → b ≠ 0 → c ≠ 0 → b ^ 2 = a ^ 3 - 2 →
    c ^ 2 = aeval a (shiftedPowerAddOne n) → logHeight₁ c ≤ β * Real.log |(NumberField.discr F : ℝ)| + s

structure CurveArithmeticPrerequisites : Prop extends FieldArithmeticInputs where
  slope : PoleBoundedDimension.PolePowerDimensionEstimate
  hCurve3 : PoleBoundedDimension.IdealPoleDimensionFormula
  matching2 : HyperellipticPresentationExists
  normal : MatchedGenerated
  forward2 : PointExpansionExists
  reverse : ReciprocalPresentation
  derivation2 : HyperellipticGenus
  leibniz : ExistsLaurentSeriesDerivation
  radical : DerivativeIdealPowerOfFiberwiseSeparable
  baseData11 : ScaledDifferentialDecomposition
  lowDegreePacking : HolomorphicRegularFiberAreaBound
  hFinSum : FinitePlaceLogSumFormula
  input_bound : PrimeSumBoundForInteger
  extensionData : SexticFamilyGeometry
  compatibility3 : UniformSexticDivisorialBounds
  fieldData2 : EventualSexticMassBound
  rootData3 : SexticRationalPointBounds
  rootExtension : UnboundedRationalPointHeights
  initial4 : RationalRootFieldHeightFormula
  final2 : QuadraticDiscriminantHeightBound

def CurveArithmeticConsequences : Prop := CurveArithmeticPrerequisites → GenusExistence
def TwoPlaceRiemannRochReduction : Prop := CurveArithmeticPrerequisites → TwoPlaceRiemannRoch
def SuperellipticGenusBoundOfPrerequisites : Prop := CurveArithmeticPrerequisites → RootExpansionIntegralityCriterion → TwoPlaceRiemannRoch → RootExtensionGenusFormula
def CurveReductionReduction : Prop := CurveArithmeticPrerequisites → CurveReductionExistence
def WittAuxiliaryPolynomialOfCurveArithmetic : Prop := CurveArithmeticPrerequisites → IsPluriformOfLocalDifferentials
def AreaBoundReduction : Prop := CurveArithmeticPrerequisites → RootCountingAreaBound
def UnitMassReduction : Prop := CurveArithmeticPrerequisites → RootCountingAreaBound → UnitMassDifferential
def HeightInequalityReduction : Prop := CurveArithmeticPrerequisites → UnitMassFormHeightBound
def SexticReductionFromLift : Prop := CurveArithmeticPrerequisites → OrderNonnegAtMatchingValuation → SexticReduction
def SpecializationLiftReduction : Prop := CurveArithmeticPrerequisites → OrderNonnegAtMatchingValuation
def SexticCoverPowerAndGenusFromInputs : Prop := CurveArithmeticPrerequisites → GenusExistence → RadicalEmbeddingLift → RootExtensionGenusFormula → SexticReduction → SexticCoverPowerAndGenus
def ExplicitFamilyReduction : Prop :=
  CurveArithmeticPrerequisites → RadicalExtensionExistence → RadicalEmbeddingLift → CurveReductionExistence → RadicalReductionGenus → SexticCoverPowerAndGenus → SexticCoverConstruction
def ExceptionalCoefficientReduction : Prop := CurveArithmeticPrerequisites → IsPluriformOfLocalDifferentials → UnitMassDifferential → PolynomialMassScalingAndFiniteness → UnitMassFormHeightBound → SexticCoverConstruction → ExceptionalPlaceCoefficientLowerBound
def QuadraticTwistGenusReduction : Prop := CurveArithmeticPrerequisites → RootExpansionIntegralityCriterion → QuadraticTwistGenus
def OcticDifferentialReduction : Prop := CurveArithmeticPrerequisites → SeparableReductionModulus → OcticDifferentialIntegrality
def OcticFunctionFieldExistenceFromInputs : Prop :=
  CurveArithmeticPrerequisites → GenusExistence → RadicalExtensionExistence → RadicalEmbeddingLift → CurveReductionExistence → RadicalReductionGenus → SeparableReductionModulus → QuadraticTwistGenus → BiquadraticCurveGoodReduction
def OcticHeightReduction : Prop :=
  CurveArithmeticPrerequisites → IsPluriformOfLocalDifferentials → LogDerivativeValuationBound → UnitMassDifferential → PolynomialMassScalingAndFiniteness → UnitMassFormHeightBound → SeparableReductionModulus → OcticDifferentialIntegrality → BiquadraticCurveGoodReduction → OcticHeightBound
def DiscriminantBoundReduction2 : Prop := CurveArithmeticPrerequisites → OcticHeightBound → DiscriminantCoefficientLowerBound

theorem coefficient_and_discriminant_bounds (b : CurveArithmeticPrerequisites) (gen : CurveArithmeticConsequences) (regular5 : RadicalExtensionExistence) (hCoeff26 : RadicalEmbeddingLift) (par : RootExpansionIntegralityCriterion)
    (two : TwoPlaceRiemannRochReduction) (hScaled14 : SuperellipticGenusBoundOfPrerequisites) (hyp : CurveReductionReduction) (red : RadicalReductionGenus) (loc : WittAuxiliaryPolynomialOfCurveArithmetic)
    (log : LogDerivativeValuationBound) (hAnalyticInput5 : AreaBoundReduction) (hUnitMass : UnitMassReduction) (law : PolynomialMassScalingAndFiniteness) (hHeightReduction2 : HeightInequalityReduction) (div : SexticReductionFromLift)
    (specializationCriterion : SexticCoverPowerAndGenusFromInputs) (cof : ExplicitFamilyReduction) (one : ExceptionalCoefficientReduction) (hReduction63 : SeparableReductionModulus) (closure5 : QuadraticTwistGenusReduction)
    (start2 : OcticDifferentialReduction) (initialBound3 : OcticFunctionFieldExistenceFromInputs) (step6 : OcticHeightReduction) (fin : DiscriminantBoundReduction2)
    (hDivisor6 : SpecializationLiftReduction) : ExceptionalPlaceCoefficientLowerBound ∧ DiscriminantCoefficientLowerBound :=
  ⟨one b (loc b) (hUnitMass b (hAnalyticInput5 b)) law (hHeightReduction2 b)
      (cof b regular5 hCoeff26 (hyp b) red (specializationCriterion b (gen b) hCoeff26 (hScaled14 b par (two b)) (div b (hDivisor6 b)))),
    fin b (step6 b (loc b) log (hUnitMass b (hAnalyticInput5 b)) law (hHeightReduction2 b) hReduction63 (start2 b hReduction63)
      (initialBound3 b (gen b) regular5 hCoeff26 (hyp b) red hReduction63 (closure5 b par)))⟩

end ArithmeticCore.MilnorWood2.Algebra3
