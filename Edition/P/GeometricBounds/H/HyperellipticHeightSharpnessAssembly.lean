/- Reading edition
Defines arithmetic and analytic hypotheses for hyperelliptic curves and combines them to
exclude coefficients below one in two families of proposed height bounds.
-/

import P.GeometricBounds.F.FunctionFieldReconstructionCriteria
import P.GeometricBounds.D.DifferentialHeightCoefficientSharpness

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
namespace ArithmeticCore.MilnorWood2.Algebra3
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

section
variable {k K Λ : Type} [Field k] [Field K] [Algebra k K] [CommRing Λ]

def IsSplitEvenHyperellipticPolynomial (g : ℕ) (G : k[X]) : Prop := (2 : k) ≠ 0 ∧ G.Separable ∧ G.natDegree = 2 * g + 2 ∧ IsSquare G.leadingCoeff

def HasGoodHyperellipticReductionAwayFrom (g : ℕ) (G : ℤ[X]) (N : ℤ) : Prop :=
  ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → IsSplitEvenHyperellipticPolynomial g (G.map (Int.castRingHom κ))

def IsHyperellipticPresentation (G : k[X]) (x y : K) : Prop := Transcendental k x ∧ y ^ 2 = aeval x G ∧ adjoin k {x, y} = ⊤

def IsLocalExpansionAt (j : K →ₐ[k] k⸨X⸩) (x y : K) (a b : k) : Prop :=
  j x = algebraMap k _ a + HahnSeries.single 1 1 ∧ (j y).order = 0 ∧ (j y).coeff 0 = b ∧ b ≠ 0

def ConstantInDerivativeIdeal (R : Λ) (G : Λ[X]) : Prop := C R ∈ Ideal.span {G, derivative G}

def HasLogDerivativeValuationBound (O : ValuationSubring K) (D : Derivation ℤ K K) (x y η : K) : Prop :=
  ∃ u ∈ Subfield.closure {x, y}, O.valuation η ≤ O.valuation (D u / u)

def mass2 (p G : ℂ[X]) : ℝ≥0∞ := ∫⁻ z : ℂ, ‖p.eval z‖ₑ ^ 2 / ‖G.eval z‖ₑ

def sexticFamily (t : Λ) : Λ[X] :=
  (4 * X ^ 2 - 4 * X + 3) * (C t * (X - 1) ^ 2 + X * (X + 2)) * (C t * ((X - 1) * (X - 3)) + X ^ 2)

def quarticPolynomial2 : ℤ[X] := 25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62
end

def ForAllSeparableHyperellipticModels (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], k[X] → K → K → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X]) (x y : K), (2 : k) ≠ 0 → G.Separable →
    0 < G.natDegree → IsHyperellipticPresentation G x y → P G x y

def ForPointedDifferentials (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], (K →ₐ[k] k⸨X⸩) → k[X] → k[X] → k⸨X⸩ → k → Prop) :
    Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩), IsSplitEvenHyperellipticPolynomial g G → IsHyperellipticPresentation G x y → HasRiemannRochGenus k K g → IsLocalExpansionAt j x y a b → p.natDegree + 1 ≤ g →
    P j G p (j (aeval x p / y)) (p.eval a / b)

def HyperellipticPresentationExists : Prop := ∀ (k : Type) [Field k] (G : k[X]),
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x y : K), IsHyperellipticPresentation G x y

def MatchedGenerated : Prop := ForAllSeparableHyperellipticModels fun {k K} _ _ _ _ x y => finrank k⟮x⟯ K = 2 ∧
  (∀ p q : k[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0) ∧ ∀ f : K,
    (∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y) ∧
    (IsIntegral (Algebra.adjoin k {x}) f ↔ ∃ p q : k[X], f = aeval x p + aeval x q * y)

def PointExpansionExists : Prop := ForAllSeparableHyperellipticModels fun G x y => ∀ a b, b ≠ 0 → b ^ 2 = G.eval a → ∃ j, IsLocalExpansionAt j x y a b

def ReciprocalPresentation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G : k[X]), IsSplitEvenHyperellipticPolynomial g G →
  (reflect (2 * g + 2) G).Separable ∧ 0 < (reflect (2 * g + 2) G).natDegree ∧
    ∀ x y : K, IsHyperellipticPresentation G x y → IsHyperellipticPresentation (reflect (2 * g + 2) G) x⁻¹ (y / x ^ (g + 1))

def HyperellipticGenus : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (G : k[X])
  (x y : K), IsSplitEvenHyperellipticPolynomial g G → IsHyperellipticPresentation G x y → HasRiemannRochGenus k K g

def GoodGenusReductionAtUnitPlace : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), HasGoodHyperellipticReductionAwayFrom g G N → w N = 1 → IsHyperellipticPresentation (G.map (Int.castRingHom F)) x y → HasGoodGenusReduction K g w.1

def ExistsLaurentSeriesDerivation : Prop := ∀ (k : Type) [Field k], ∃ D : Derivation k k⸨X⸩ k⸨X⸩, ∀ f, D f = LaurentSeries.derivative k f

def DerivativeIdealPowerOfFiberwiseSeparable : Prop := ∀ (Λ : Type) [CommRing Λ] (G : Λ[X]) (N : Λ),
  (∀ (κ : Type) [Field κ] (ρ : Λ →+* κ), ρ N ≠ 0 → (G.map ρ).Separable) → ∃ e : ℕ, ConstantInDerivativeIdeal (N ^ e) G

def ScaledDifferentialDecomposition : Prop := ∀ (Λ L M : Type) [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M] (D : Derivation Λ L M) (O : ValuationSubring L) (g : ℕ) (G p : Λ[X]) (R : Λ)
  (x y : L), (∀ c, algebraMap Λ L c ∈ O) → G.natDegree ≤ 2 * g + 2 → p.natDegree + 1 ≤ g → ConstantInDerivativeIdeal R G →
  ConstantInDerivativeIdeal R (reflect (2 * g + 2) G) → y ≠ 0 → y ^ 2 = aeval x G → ∃ a ∈ O, ∃ b ∈ O, ∃ u ∈ O, ∃ v ∈ O,
    u ∈ Subfield.closure {x, y} ∧ v ∈ Subfield.closure {x, y} ∧
      (algebraMap Λ L R * aeval x p / y) • D x = a • D u + b • D v

def DifferentialRegularityAndValue : Prop := ForPointedDifferentials fun j _ _ η c => IsPluriform2 1 (regularOff2 j) η ∧ η.coeff 0 = c

def HolomorphicRegularFiberAreaBound : Prop := ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (h : ℂ → ℝ≥0∞), IsOpen U → DifferentiableOn ℂ Φ U → Measurable h →
  ∫⁻ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z ≤ ∫⁻ z in U, h z * ‖deriv Φ z‖ₑ ^ 2

def UnitMassOfFourMassLeOne : Prop := ForPointedDifferentials fun j G p η _ => ∀ σ, 4 * mass2 (p.map σ) (G.map σ) ≤ 1 → HasUnitMass2 1 (regularOff2 j) η σ

def EventuallyFourScaledMassLeOne : Prop := ∀ (g : ℕ) (G p : ℂ[X]), IsSplitEvenHyperellipticPolynomial g G → p.natDegree + 1 ≤ g →
  ∀ᶠ c : ℕ in Filter.atTop, 4 * mass2 (C (c : ℂ)⁻¹ * p) G ≤ 1

def FinitePlaceLogSumFormula : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : F) (e R : ℕ) (c : FinitePlace F → F), b ≠ 0 →
  R ≠ 0 → (∀ v, c v = R * (if v a < 1 then 1 else a ^ e) / b) → {v : FinitePlace F | v (c v) ≠ 1}.Finite ∧
    ∑ᶠ v : FinitePlace F, Real.log (v (c v)) = e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v b) - e * log⁺ (v a))

def PrimeSumBoundForInteger : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 → ∃ S : Finset (FinitePlace F),
  (∀ w ∉ S, w n = 1) ∧ 0 ≤ primeSum2 (S : Set (FinitePlace F)) ∧
    primeSum2 (S : Set (FinitePlace F)) ≤ finrank ℚ F * Real.log |(n : ℝ)|

def HyperellipticEvaluationHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (e R : ℕ) (G : ℤ[X]) (N : ℤ) (a b : F)
  (p : InfinitePlace F → F[X]), N ≠ 0 → R ≠ 0 → HasGoodHyperellipticReductionAwayFrom (e + 1) G N → b ≠ 0 → b ^ 2 = aeval a G →
  (∀ v, (p v).natDegree ≤ e ∧ (p v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
    4 * mass2 ((p v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1) →
  (∀ (L : Type) [Field L] [Algebra F L] (D : Derivation ℤ L L) (O : ValuationSubring L) (x y : L), y ≠ 0 →
    y ^ 2 = aeval x G → HasLogDerivativeValuationBound O D x y (R * x ^ e / y * D x) ∧
      (O.valuation (algebraMap F L a) < 1 → HasLogDerivativeValuationBound O D x y (R / y * D x))) →
  ∃ A : Subalgebra F F⸨X⸩, IsPointedCurve2 (e + 1) A ∧
    (∀ w : FinitePlace F, w N = 1 → w (small (e + 1)) = 1 → HasSmoothIntegralModel (e + 1) A w.1) ∧
    ∀ h, FormsLe2 1 (extend2 A F) h → e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) ≤ h

def LogDerivativeBoundOfLocalUnitDerivative : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (G : ℤ[X]) (x y : L),
  x ∈ O → y ≠ 0 → y ^ 2 = aeval x G → O.valuation 2 = 1 → (∃ i ≤ 2, O.valuation (aeval x (derivative^[i] G)) = 1) →
    HasLogDerivativeValuationBound O D x y (1 / y * D x)

def SexticFamilyGeometry : Prop := ∀ (κ : Type) [Field κ] (t : κ), (6 : κ) ≠ 0 →
  (t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 → IsSplitEvenHyperellipticPolynomial 2 (sexticFamily t)) ∧
  (∀ x, (∀ i ≤ 2, (derivative^[i] (sexticFamily t)).eval x = 0) → t = 0 ∧ x = 0) ∧
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (sexticFamily t))).eval 0 ≠ 0

def MonomialLiftOfResiduePowers : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L), y ≠ 0 →
  y ^ 2 = aeval x (sexticFamily t) → O.valuation 6 = 1 → O.valuation t < 1 → O.valuation x < 1 → HasLogDerivativeValuationBound O D x y (x / y * D x)

def UniformSexticDivisorialBounds : Prop := ∃ R : ℕ, R ≠ 0 ∧ ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
  (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (sexticFamily t) →
    HasLogDerivativeValuationBound O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → HasLogDerivativeValuationBound O D x y (R / y * D x))

def EventualSexticMassBound : Prop := ∃ c t₀ : ℕ, c ≠ 0 ∧ ∀ t : ℕ, t₀ ≤ t → 4 * mass2 (C (t / c : ℂ) * (X - 1)) (sexticFamily (t : ℂ)) ≤ 1

def SexticRationalPointBounds : Prop := ∀ (t : ℕ) (a : ℚ), 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  (∃ b : ℚ, b ≠ 0 ∧ b ^ 2 = aeval a (sexticFamily (t : ℤ))) ∧ |a| ≤ 1 ∧ 1 / 8 ≤ |a - 1| ∧ 2 * Real.log t - 5 ≤ logHeight₁ a

def FixedCurveHeightDiscriminantBound : Prop := ∀ (e r : ℕ) (G : ℤ[X]) (N : ℤ) (α β B : ℝ), N ≠ 0 → HasGoodHyperellipticReductionAwayFrom (e + 1) G N →
  WeightedDifferentialHeightBound (e + 1) r α β B → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b : F), finrank ℚ F ≤ r →
    b ≠ 0 → b ^ 2 = aeval a G → e * logHeight₁ a ≤ β * Real.log |(NumberField.discr F : ℝ)| + c

def ExplicitHyperellipticGoodReduction : Prop := HasGoodHyperellipticReductionAwayFrom 2 (X ^ 6 - 2) 6 ∧ ∀ r : ℕ, 0 < r → HasGoodHyperellipticReductionAwayFrom (2 * r - 1) (quarticPolynomial2.comp (X ^ r)) (930 * r)

def UnboundedRationalPointHeights : Prop := ∀ M : ℝ, (∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧ M ≤ logHeight₁ u) ∧
  ∃ z v : ℚ, v ≠ 0 ∧ v ^ 2 = aeval z quarticPolynomial2 ∧ M ≤ logHeight₁ z

def RationalRootFieldHeightFormula : Prop := ∀ (z : ℚ) (r : ℕ), 0 < r → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (θ : F),
  θ ^ r = z ∧ ℚ⟮θ⟯ = ⊤ ∧ finrank ℚ F ≤ r ∧ r * logHeight₁ θ = finrank ℚ F * logHeight₁ z

def DiscriminantBoundOfGeneratorHeight : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F), ℚ⟮θ⟯ = ⊤ →
  Real.log |(NumberField.discr F : ℝ)| ≤ (2 * finrank ℚ F - 2) * logHeight₁ θ + finrank ℚ F ^ 2

def QuadraticDiscriminantHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F) (u : ℚ), ℚ⟮θ⟯ = ⊤ → θ ^ 2 = u →
  IsSquare u.den → finrank ℚ F = 2 → Real.log |(NumberField.discr F : ℝ)| ≤ logHeight₁ u + 2

structure FieldArithmeticInputs : Prop where
  closure : IntegralClosureProperties
  place_properties : PlaceProperties
  closureBound : PoleFunctionExists
  order_nonpos_and_gap_encard_eq : RegularRingFacts
  scheme_geometric_inputs : SchemeSetting2
  riemann_roch_genus_realization : PoleBoundedDimension.RiemannRochGenusRealization

def PointExpansionFromNormalForm : Prop := MatchedGenerated → PointExpansionExists
def GenusFromCurveInputs : Prop := FieldArithmeticInputs → MatchedGenerated → PointExpansionExists → ReciprocalPresentation → HyperellipticGenus
def GoodGenusReductionFromMatchedInputs : Prop := HyperellipticPresentationExists → MatchedGenerated → HyperellipticGenus → GoodGenusReductionAtUnitPlace
def RegularityFromDifferentialInputs : Prop := FieldArithmeticInputs → ExistsLaurentSeriesDerivation → ReciprocalPresentation → ScaledDifferentialDecomposition → DifferentialRegularityAndValue
def UnitMassCriterionFromArithmeticInputs : Prop := FieldArithmeticInputs → ExistsLaurentSeriesDerivation → MatchedGenerated → HolomorphicRegularFiberAreaBound → UnitMassOfFourMassLeOne
def HeightLowerBoundFromLocalInputs : Prop :=
  FieldArithmeticInputs → HyperellipticPresentationExists → PointExpansionExists → HyperellipticGenus → GoodGenusReductionAtUnitPlace → ExistsLaurentSeriesDerivation → DifferentialRegularityAndValue → UnitMassOfFourMassLeOne → FinitePlaceLogSumFormula → HyperellipticEvaluationHeightBound
def SexticBoundsFromLocalEstimates : Prop := ReciprocalPresentation → DerivativeIdealPowerOfFiberwiseSeparable → ScaledDifferentialDecomposition → LogDerivativeBoundOfLocalUnitDerivative → SexticFamilyGeometry → MonomialLiftOfResiduePowers → UniformSexticDivisorialBounds
def FirstSharpnessFromSexticFamily : Prop := PrimeSumBoundForInteger → HyperellipticEvaluationHeightBound → SexticFamilyGeometry → UniformSexticDivisorialBounds → EventualSexticMassBound → SexticRationalPointBounds → RootsHeightSharp
def FixedCurveBoundFromHeightInputs : Prop := ReciprocalPresentation → DerivativeIdealPowerOfFiberwiseSeparable → ScaledDifferentialDecomposition → EventuallyFourScaledMassLeOne → PrimeSumBoundForInteger → HyperellipticEvaluationHeightBound → FixedCurveHeightDiscriminantBound
def SecondSharpnessFromRootFields : Prop :=
  FixedCurveHeightDiscriminantBound → ExplicitHyperellipticGoodReduction → UnboundedRationalPointHeights → RationalRootFieldHeightFormula → DiscriminantBoundOfGeneratorHeight → QuadraticDiscriminantHeightBound → DiscriminantCoefficientSharp

theorem arithmetic_conclusions_of_inputs (e : FieldArithmeticInputs) (hExplicit : HyperellipticPresentationExists) (hMatched6 : MatchedGenerated) (exp : PointExpansionFromNormalForm) (rev : ReciprocalPresentation)
    (gen : GenusFromCurveInputs) (red : GoodGenusReductionFromMatchedInputs) (hHeightGap2 : ExistsLaurentSeriesDerivation) (radical3 : DerivativeIdealPowerOfFiberwiseSeparable) (res : ScaledDifferentialDecomposition) (hReverseLift : RegularityFromDifferentialInputs)
    (hAnalyticInput5 : HolomorphicRegularFiberAreaBound) (hUnitMass : UnitMassCriterionFromArithmeticInputs) (fin : EventuallyFourScaledMassLeOne) (sum : FinitePlaceLogSumFormula) (hSmallStep : PrimeSumBoundForInteger) (low : HeightLowerBoundFromLocalInputs)
    (node2 : LogDerivativeBoundOfLocalUnitDerivative) (regular5 : SexticFamilyGeometry) (monomialLift : MonomialLiftOfResiduePowers) (log : SexticBoundsFromLocalEstimates) (hTransfer64 : EventualSexticMassBound) (hRegularBound4 : SexticRationalPointBounds)
    (one : FirstSharpnessFromSexticFamily) (fix : FixedCurveBoundFromHeightInputs) (padded : ExplicitHyperellipticGoodReduction) (exists_large_value : UnboundedRationalPointHeights) (rootField : RationalRootFieldHeightFormula)
    (coeffBound13 : DiscriminantBoundOfGeneratorHeight) (extraInput3 : QuadraticDiscriminantHeightBound) (two : SecondSharpnessFromRootFields) : RootsHeightSharp ∧ DiscriminantCoefficientSharp :=
  have g := gen e hMatched6 (exp hMatched6) rev
  have h := low e hExplicit (exp hMatched6) g (red hExplicit hMatched6 g) hHeightGap2 (hReverseLift e hHeightGap2 rev res) (hUnitMass e hHeightGap2 hMatched6 hAnalyticInput5) sum
  ⟨one hSmallStep h regular5 (log rev radical3 res node2 regular5 monomialLift) hTransfer64 hRegularBound4, two (fix rev radical3 res fin hSmallStep h) padded exists_large_value rootField coeffBound13 extraInput3⟩

end ArithmeticCore.MilnorWood2.Algebra3
