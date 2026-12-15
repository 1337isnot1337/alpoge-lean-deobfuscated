/- Reading edition
States propositions about weighted minors, definability closure rules, valuation
extensions, integrality bounds, global heights and product formula totals, with
implications between them, and bundles them into a structure of estimates.
-/

import P.SurfaceInequalities.V.ValuedPointsAndWeightedMinors
import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites
import P.SurfaceInequalities.V.ValuationBoxStatements
import P.Arithmetic.H.HeightsAndSpecializationQuantifier

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter Module ValuedFunctionFields IntermediateField Coordinates4
open scoped NNReal Classical Pointwise

set_option linter.unusedVariables false

def forallNonarchData (p : ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (_ : k → ℝ) (_ : Matrix (Fin r) J k), (J → ℝ) → Prop) :
    Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ),
  IsNonarchimedean v → (∀ j, ∃ c, ω j = v c) → p k J r v A ω

def WeightedMinorProperties : Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (A : Matrix (Fin r) J k),
  (LinearIndependent k A ↔ ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0) ∧
  ∀ (v : AbsoluteValue k ℝ) (ω : J → ℝ), (∀ j, 0 ≤ ω j) →
    (∀ g : Matrix (Fin r) (Fin r) k, weightedMaxMinor v (g * A) ω = v g.det * weightedMaxMinor v A ω) ∧
    (∀ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ weightedMaxMinor v A ω) ∧ 1 ≤ distortionFactor v A ω ∧
    ((∃ σ : Fin r → J, weightedMaxMinor v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ weightedMaxMinor v A ω = 0) ∧
    (LinearIndependent k A → (∀ j, 0 < ω j) → 0 < weightedMaxMinor v A ω)

def NormComparisonAndNormalization : Prop := forallNonarchData fun k J _ _ r v A ω => (0 < weightedMaxMinor v A ω → ∀ a,
  (⨆ i, v (a i)) ≤ distortionFactor v A ω * norm2 v A ω a ∧ norm2 v A ω a ≤ distortionFactor v A ω * ⨆ i, v (a i)) ∧
  ((∀ a, norm2 v A ω a = ⨆ i, v (a i)) → weightedMaxMinor v A ω = 1 ∧ distortionFactor v A ω = 1)

def cramerDualNormStatement : Prop := forallNonarchData fun k J _ _ r v A ω => (∃ c, weightedMaxMinor v A ω = v c) ∧ (0 < weightedMaxMinor v A ω → ∀ p (t : ℝ), 0 ≤ t →
  ((∀ a, norm2 v A ω a ≤ 1 → v (∑ i, a i * p i) ≤ t) ↔ weightedCramerRatio v A ω p ≤ t))

def Span : Prop := forallNonarchData fun k J _ _ r v A _ => 0 < weightedMaxMinor v A 1 → ∀ y, (∃ c : J → k, (∀ j, v (c j) ≤ 1) ∧
  y = A.mulVec c) ↔ ∀ (σ : Fin r → J) i, v ((A.submatrix id σ).updateCol i y).det ≤ weightedMaxMinor v A 1

section

variable {K : Type} [Field K] (A : Subfield K)

structure AlgebraicRules : Prop where
  congr : ∀ f g, IsRegularFamily2 A f → (∀ᶠ τ in gen K, f τ = g τ) → IsRegularFamily2 A g
  atom : ∀ a ∈ A, IsRegularFamily2 A fun τ => τ.φ a
  nat : ∀ n : ℕ, IsRegularFamily2 A fun _ => n
  add : ∀ f g, IsRegularFamily2 A f → IsRegularFamily2 A g → IsRegularFamily2 A fun τ => f τ + g τ
  sub : ∀ f g, IsRegularFamily2 A f → IsRegularFamily2 A g → IsRegularFamily2 A fun τ => f τ - g τ
  mul : ∀ f g, IsRegularFamily2 A f → IsRegularFamily2 A g → IsRegularFamily2 A fun τ => f τ * g τ
  div : ∀ f g, IsRegularFamily2 A f → IsRegularFamily2 A g → IsRegularFamily2 A fun τ => f τ / g τ
  det : ∀ (r : ℕ) (M : ∀ τ : ValuedPoint K, Matrix (Fin r) (Fin r) τ.k), (∀ i j, IsRegularFamily2 A fun τ => M τ i j) →
    IsRegularFamily2 A fun τ => (M τ).det

structure RatioRules : Prop where
  congr : ∀ f g, IsRatioOfValuationSuprema A f → (∀ᶠ τ in gen K, f τ = g τ) → IsRatioOfValuationSuprema A g
  atom : ∀ f, IsRegularFamily2 A f → IsRatioOfValuationSuprema A fun τ => τ.v (f τ)
  zero : IsRatioOfValuationSuprema A fun _ => 0
  one : IsRatioOfValuationSuprema A fun _ => 1
  mul : ∀ f g, IsRatioOfValuationSuprema A f → IsRatioOfValuationSuprema A g → IsRatioOfValuationSuprema A fun τ => f τ * g τ
  inv : ∀ f, IsRatioOfValuationSuprema A f → IsRatioOfValuationSuprema A fun τ => (f τ)⁻¹
  pow : ∀ f (n : ℕ), IsRatioOfValuationSuprema A f → IsRatioOfValuationSuprema A fun τ => f τ ^ n
  max : ∀ f g, IsRatioOfValuationSuprema A f → IsRatioOfValuationSuprema A g → IsRatioOfValuationSuprema A fun τ => max (f τ) (g τ)
  min : ∀ f g, IsRatioOfValuationSuprema A f → IsRatioOfValuationSuprema A g → IsRatioOfValuationSuprema A fun τ => min (f τ) (g τ)
  prod : ∀ (ι : Type) (s : Finset ι) (f : ι → ValuedPoint K → ℝ), (∀ i ∈ s, IsRatioOfValuationSuprema A (f i)) → IsRatioOfValuationSuprema A fun τ => ∏ i ∈ s, f i τ
  sup : ∀ (ι : Type) [Finite ι] (f : ι → ValuedPoint K → ℝ), (∀ i, IsRatioOfValuationSuprema A (f i)) → IsRatioOfValuationSuprema A fun τ => ⨆ i, f i τ
  inf : ∀ (ι : Type) [Finite ι] (f : ι → ValuedPoint K → ℝ), (∀ i, IsRatioOfValuationSuprema A (f i)) → IsRatioOfValuationSuprema A fun τ => ⨅ i, f i τ

structure LogRatioRules : Prop where
  congr : ∀ f g, IsLogRatioDefinable A f → (∀ᶠ τ in gen K, f τ = g τ) → IsLogRatioDefinable A g
  log : ∀ f, IsRatioOfValuationSuprema A f → IsLogRatioDefinable A fun τ => Real.log (f τ)
  zero : IsLogRatioDefinable A fun _ => 0
  add : ∀ f g, IsLogRatioDefinable A f → IsLogRatioDefinable A g → IsLogRatioDefinable A fun τ => f τ + g τ
  neg : ∀ f, IsLogRatioDefinable A f → IsLogRatioDefinable A fun τ => -f τ
  int : ∀ f (n : ℤ), IsLogRatioDefinable A f → IsLogRatioDefinable A fun τ => n * f τ
  max : ∀ f g, IsLogRatioDefinable A f → IsLogRatioDefinable A g → IsLogRatioDefinable A fun τ => max (f τ) (g τ)
  min : ∀ f g, IsLogRatioDefinable A f → IsLogRatioDefinable A g → IsLogRatioDefinable A fun τ => min (f τ) (g τ)
  inf : ∀ (ι : Type) [Finite ι] (f : ι → ValuedPoint K → ℝ), (∀ i, IsLogRatioDefinable A (f i)) → IsLogRatioDefinable A fun τ => ⨅ i, f i τ

end

def AlgebraicClosureRules : Prop := ∀ (K : Type) [Field K] (A : Subfield K), AlgebraicRules A

def supSizeStatement : Prop := ∀ (K : Type) [Field K] (S T : Finset K), (∀ τ : ValuedPoint K, 0 ≤ τ.max3 S ∧
  τ.max3 (S ∪ T) = max (τ.max3 S) (τ.max3 T) ∧ (∀ a ∈ S, τ.v (τ.φ a) ≤ τ.max3 S) ∧ (∀ a, τ.max3 {a} = τ.v (τ.φ a)) ∧
    (S.Nonempty → ∃ a ∈ S, τ.max3 S = τ.v (τ.φ a))) ∧
  ∀ᶠ τ in gen K, τ.max3 (S * T) = τ.max3 S * τ.max3 T ∧ (0 < τ.max3 S ↔ ∃ a ∈ S, a ≠ 0)

def RatioClosureRules : Prop := ∀ (K : Type) [Field K] (A : Subfield K), RatioRules A
def LogRatioClosureRules : Prop := ∀ (K : Type) [Field K] (A : Subfield K), LogRatioRules A

def matrixHeightRatioRules : Prop := ∀ (K J : Type) [Field K] [Fintype J] (A : Subfield K) (r : ℕ)
  (M : ∀ τ : ValuedPoint K, Matrix (Fin r) J τ.k) (ω : ValuedPoint K → J → ℝ), (∀ i j, IsRegularFamily2 A fun τ => M τ i j) →
  (∀ j, IsRatioOfValuationSuprema A fun τ => ω τ j) → IsRatioOfValuationSuprema A (fun τ => weightedMaxMinor τ.v (M τ) (ω τ)) ∧ IsRatioOfValuationSuprema A (fun τ => distortionFactor τ.v (M τ) (ω τ)) ∧
    ∀ p : ∀ τ : ValuedPoint K, Fin r → τ.k, (∀ i, IsRegularFamily2 A fun τ => p τ i) → IsRatioOfValuationSuprema A fun τ => weightedCramerRatio τ.v (M τ) (ω τ) (p τ)

def IsTrivialOnPositiveNaturals {K : Type} [Field K] (β : Valuation K ℝ≥0) : Prop := ∀ n : ℕ, n ≠ 0 → β n = 1

def IsValuationDominated {K : Type} [Field K] (S T : Finset K) : Prop := ∀ β : Valuation K ℝ≥0, IsTrivialOnPositiveNaturals β → ∀ s ∈ S, ∃ t ∈ T, β s ≤ β t

def valuationExtensionStatement2 : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (v : Valuation K ℝ≥0),
  ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def nonintegralValuationStatement : Prop := ∀ (R M : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field M] [Algebra R M]
  [IsFractionRing R M] (c : M), c ∉ (algebraMap R M).range →
    ∃ β : Valuation M ℝ≥0, (∀ a, β (algebraMap R M a) ≤ 1) ∧ 1 < β c

def Integral : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K),
  (∀ β : Valuation K ℝ≥0, IsTrivialOnPositiveNaturals β → (∀ a ∈ s, β a ≤ 1) → β y ≤ 1) → IsIntegral (Algebra.adjoin ℚ (s : Set K)) y

def IntegralityCriterion : Prop := ∀ (K : Type) [Field K] [CharZero K] (s : Finset K) (y : K),
  IsIntegral (Algebra.adjoin ℚ (s : Set K)) y → ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : ValuedPoint K in gen K,
    (∀ a ∈ s, τ.v (τ.φ a) ≤ 1) →
    τ.v M * τ.v (τ.φ y) ≤ L ∧ (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ y) ≤ 1)

def FrameHeightBounds : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T : Finset K), IsValuationDominated S T →
  ∃ M L : ℕ, M ≠ 0 ∧ L ≠ 0 ∧ ∀ᶠ τ : ValuedPoint K in gen K, τ.v M * τ.max3 S ≤ L * τ.max3 T ∧
    (IsNonarchimedean τ.v → τ.v M * τ.max3 S ≤ τ.max3 T)

def ExistsScalarPowerDomination : Prop := ∀ (K : Type) [Field K] [CharZero K] (H S : Finset K), 1 ∈ H →
  Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K → ∃ (f : K) (n : ℕ), f ≠ 0 ∧ IsValuationDominated ({f} * S) (H ^ n)

def finsetHeight {K : Type} (φ : K → Qbar) (S : Finset K) : ℝ := absoluteLogHeight2 fun a : S => φ a

def forallAlgebraicFamily (p : ∀ (I : Type) (_ : Filter I) (K : Type) [Field K] (_ : I → K → Qbar) (κ : Type) [Finite κ],
    (κ → K) → Prop) : Prop := ∀ (I : Type) (U : Filter I) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (φ : I → K → Qbar) (κ : Type) [Finite κ] (a : κ → K), EventuallyRingHom2 U (B := fun _ => Qbar) φ →
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K → p I U K φ κ a

def EffectiveMixedShimuraModelForm : Prop := forallAlgebraicFamily fun I U K _ φ κ _ a => (∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  (∀ᶠ i in U, 0 ≤ finsetHeight (φ i) S ∧ finsetHeight (φ i) (S * T) = finsetHeight (φ i) S + finsetHeight (φ i) T) ∧
    (IsValuationDominated S T → ∃ C, ∀ᶠ i in U, finsetHeight (φ i) S ≤ finsetHeight (φ i) T + C)) ∧ (∀ f i, finsetHeight (φ i) {f} = 0) ∧
  ∀ (ι : Type) [Fintype ι] (c : ι → K), ∀ᶠ i in U, finsetHeight (φ i) (insert 1 (Finset.univ.image c)) = ht fun j => φ i (c j)

def AlgebraicMapHeightBound : Prop := forallAlgebraicFamily fun I U K _ φ κ _ a => ∀ (ι : Type) [Finite ι] (c : ι → K),
  ∃ C, ∀ᶠ i in U, ht (fun j => φ i (c j)) ≤ C * (ht (fun t => φ i (a t)) + 1)

def FiniteStepsAndLogSupMoment : Prop := ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ i : K →+* Ω, (∀ A f, IsLogRatioDefinable A f → IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => f ⟨Ω, i, valuationToAbsoluteValue b.1⟩) ∧ ∀ (S : Finset K), ∀ s ∈ S, s ≠ 0 →
    IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S)) ∧
      mean2 (fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S)) = CurveModuli.ht L t i ({s⁻¹} * S)

def PowerDominationOfHeightBounds : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T H : Finset K) (m : ℕ), 1 ∈ H →
  (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) → Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ i : K →+* Ω,
    mean2 (fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ T)) ≤
      mean2 fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S)) →
  ∃ (f : K) (n : ℕ), f ≠ 0 ∧ IsValuationDominated ({f} * T ^ (m * n + 1)) (S ^ (m * n) * H ^ n)

def Auxiliary10 : Prop := forallAlgebraicFamily fun I U K _ φ κ _ a => ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  ∀ f : ValuedPoint K → ℝ, (∀ᶠ τ in gen K, f τ = Real.log (τ.max3 S) - Real.log (τ.max3 T)) → ∀ᶠ i in U,
    TangentFrame.ForallNumberField fun E _ _ _ => ∀ T' : Ext E, (∀ c ∈ S ∪ T, IsInBaseField E (φ i c)) →
      (Function.support fun v => f ⟨Qbar, φ i, T'.fin v⟩).Finite ∧
        T'.total_layout_size_le (fun v => f ⟨Qbar, φ i, v⟩) = finrank ℚ E * (finsetHeight (φ i) S - finsetHeight (φ i) T)

def LowerBoundOfNonnegativeFirstMoment : Prop := forallAlgebraicFamily fun I U K _ φ κ _ a => ∀ A f, IsLogRatioDefinable A f →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ i : K →+* Ω,
    0 ≤ mean2 fun b : NormalizedPlace L t => f ⟨Ω, i, valuationToAbsoluteValue b.1⟩) → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
  ∀ᶠ i in U, TangentFrame.ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, IsInBaseField E (φ i c)) →
    (Function.support fun v => f ⟨Qbar, φ i, T.fin v⟩).Finite ∧
      -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.total_layout_size_le fun v => f ⟨Qbar, φ i, v⟩

def denominatorClearingStatement : Prop := TangentFrame.ForallNumberField fun F _ _ _ => ∀ (c : Qbar) (p : Polynomial F), p ≠ 0 → Polynomial.aeval c p = 0 →
  ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ p.natDegree * finrank ℚ F * ht ![c] ∧
    ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v M * v c ≤ 1

def CommonDenominatorBound2 : Prop := forallAlgebraicFamily fun I U K _ φ κ _ a => ∀ A f, IsRatioOfValuationSuprema A f → ∃ C : ℝ, ∀ᶠ i in U,
  TangentFrame.ForallNumberField fun F _ _ _ => (∀ t, IsInBaseField F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
    Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧
      ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v M * f ⟨Qbar, φ i, v⟩ ≤ 1

def minorPropertiesStatement : Prop := WeightedMinorProperties
def NormComparisonOfWeightedMinors : Prop := WeightedMinorProperties → NormComparisonAndNormalization
def cramerDualNormReduction : Prop := WeightedMinorProperties → cramerDualNormStatement
def SpanOfWeightedMinors : Prop := WeightedMinorProperties → Span
def algebraicRulesStatement : Prop := AlgebraicClosureRules
def supSizeRulesStatement : Prop := supSizeStatement
def ratioRulesStatement : Prop := supSizeStatement → RatioClosureRules
def logRatioRulesStatement : Prop := supSizeStatement → RatioClosureRules → LogRatioClosureRules
def matrixRulesStatement : Prop := AlgebraicClosureRules → RatioClosureRules → matrixHeightRatioRules
def valuationExtensionReduction : Prop := GluingAndGenusBound.AlgebraicValuationExtension → Val.GaussValuationExtension2 → Val.GaussNormProperties2 → valuationExtensionStatement2
def ufdNonintegralValuationStatement : Prop := nonintegralValuationStatement
def IntegralReduction : Prop := valuationExtensionStatement2 → nonintegralValuationStatement → Integral
def UniformCoordinateBoundsInput : Prop := IntegralityCriterion
def FrameHeightStep : Prop := supSizeStatement → Integral → IntegralityCriterion → FrameHeightBounds
def ScalarPowerDominationInput : Prop := ExistsScalarPowerDomination
def heightsReduction : Prop := TangentFrame.PlaceProperties → supSizeStatement → FrameHeightBounds → EffectiveMixedShimuraModelForm
def AlgebraicMapImplication : Prop := TangentFrame.PlaceProperties → ExistsScalarPowerDomination → EffectiveMixedShimuraModelForm → AlgebraicMapHeightBound
def areaMeanReduction : Prop := NormMeanDegreeAxioms → supSizeStatement → FiniteStepsAndLogSupMoment
def PowerDominationReduction : Prop := NormMeanDegreeAxioms → CurveModuli.Dual → supSizeStatement → FiniteStepsAndLogSupMoment → PowerDominationOfHeightBounds
def productFormulaTotalsReduction : Prop := TangentFrame.PlaceProperties → Auxiliary10
def FirstMomentLowerBoundReduction : Prop := NormMeanDegreeAxioms → EffectiveMixedShimuraModelForm → FiniteStepsAndLogSupMoment → PowerDominationOfHeightBounds → Auxiliary10 → LowerBoundOfNonnegativeFirstMoment
def denominatorClearingReduction : Prop := TangentFrame.PlaceProperties → denominatorClearingStatement
def CommonDenominatorStep : Prop := TangentFrame.PlaceProperties → supSizeStatement → AlgebraicMapHeightBound → denominatorClearingStatement → CommonDenominatorBound2

structure BoxEstimates : Prop where
  augmentedJacobian4 : WeightedMinorProperties
  coeff_bounds : NormComparisonAndNormalization
  approximation4 : cramerDualNormStatement
  span : Span
  alg : AlgebraicClosureRules
  mon : RatioClosureRules
  trop : LogRatioClosureRules
  mat : matrixHeightRatioRules
  exists_const_bound : AlgebraicMapHeightBound
  area_mean_value_inequalities2 : FiniteStepsAndLogSupMoment
  totals : Auxiliary10
  transfer : LowerBoundOfNonnegativeFirstMoment
  clear : CommonDenominatorBound2

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
