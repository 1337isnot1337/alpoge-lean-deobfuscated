/- Reading edition
States propositions on projection transport, approximate closures, flag sums, auxiliary
polynomials, rank-two subspaces and degree maximality, and records implications assembling
them into the leading-divisor quadratic bound.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def PositiveImpliesEffective : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ t _ B => ∀ P, 0 < B P P → 0 < B (eval2 K t) P → Vojta L Ω P

def HodgeIndexProperty : Prop := ForAllIntersectionPairings fun _ _ K _ _ _ _ _ t _ B => ∀ D, B (eval2 K t) D = 0 → B D D ≤ 0

def ProjectionStepTransport : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ∀ (W W' : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] [AddCommGroup W'] [Module K W'] (G : Finset W) (A' : Submodule K W) (π : W →ₗ[K] W'),
  ∃ (G' : Finset W') (E : RationalDivisor K), (Submodule.span K (G : Set W) = ⊤ → Submodule.span K (G' : Set W') = A'.map π) ∧
    ∀ A, ∀ w ∈ A', ∀ M, A' ⊓ LinearMap.ker π ≤ A → A ≤ A' →
      (IsLeadingDivisor L Ω G A w M ↔ IsLeadingDivisor L Ω G' (A.map π) (π w) (M + E))

def ExchangeInvariance : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w w' : W) (M₁ M₂ N₁ N₂ : RationalDivisor K), IsLeadingDivisor L Ω G A w M₁ →
  IsLeadingDivisor L Ω G (A ⊔ K ∙ w) w' M₂ → IsLeadingDivisor L Ω G A w' N₁ → IsLeadingDivisor L Ω G (A ⊔ K ∙ w') w N₂ →
    MutuallyComparable L Ω (M₁ + M₂) (N₁ + N₂) ∧ B M₁ M₁ + B M₂ M₂ = B N₁ N₁ + B N₂ N₂

def ApproxClosureExists2 : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (D : RationalDivisor K), Submodule.span K (G : Set W) = ⊤ → ∃ c ch, Compatibility2 L Ω B G D c ch

def forAllApproxClosures (p : ∀ (L Ω K W : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W]
    [Module K W], Ω → K → (RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) → Finset W → RationalDivisor K → (Submodule K W → RationalDivisor K) →
    (Submodule K W → ℝ) → Prop) : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ t x B => ∀ (W : Type) [AddCommGroup W]
  [Module K W] [Module.Finite K W] (G : Finset W) D c ch, Compatibility2 L Ω B G D c ch → p L Ω K W t x B G D c ch

def ApproxClosureExists : Prop := forAllApproxClosures fun L Ω K W _ _ _ _ _ _ _ _ _ B _ _ c ch => ∀ A A' : Submodule K W, A ≤ A' →
  ∃ (r : ℕ) (G' : Finset (Fin r → K)) (D' : RationalDivisor K) (j : Submodule K (Fin r → K) → Submodule K W),
    Compatibility2 L Ω B G' D' (fun C => c (j C) - c A) (fun C => ch (j C) - ch A) ∧ j ⊤ = A' ∧
    ∀ C, A ≤ j C ∧ j C ≤ A' ∧ finrank K (j C) = finrank K A + finrank K C

def FlagSumFormula : Prop := forAllApproxClosures fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c ch => ∀ (ρ : ℕ) (o : MonomialOrd (Fin ρ))
  (e : Basis (Fin ρ) K W) M, (∀ i j, varPrecedes o i j ↔ i < j) → IsLeadingDivisorBasis L Ω o G e M →
    LinearlyEquivalent L Ω (c ⊤) (∑ i, (M i - D)) ∧ ch ⊤ = ∑ i, B (M i - D) (M i - D)

def EffectiveDivisorHeightBound : Prop := ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Submodule K W → W → Prop), (∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) → ∀ ρ, finrank K W = ρ →
    ∃ e : Basis (Fin ρ) K W, ∀ i, p (.span K (e '' {j | j < i})) (e i)

def PairingMeanFormula : Prop := ForAllIntersectionPairings fun _ Ω K _ _ _ _ _ t x B => ∀ (D : RationalDivisor K) (l : NormalizedPlace Ω x → ℝ≥0),
  (∀ (p : NormalizedPlace Ω x) u, p.1.valuationSubring.valuation u = divisorValue D p.1.valuationSubring → p.1 u = l p) →
    B (eval2 K t) D = -mean2 fun p => size2 (l p)

def IsGenericCurve : Prop := forAllApproxClosures fun _ Ω K W _ _ _ _ _ _ _ t x B G D c _ => ∀ A : Submodule K W,
  B (eval2 K t) (c A) + finrank K A * B (eval2 K t) D = avgLogCovolume (fun p : NormalizedPlace Ω x => spanGauge p.1 (G : Set W)) A

def GrowthRateBound : Prop := forAllApproxClosures fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c _ => (∃ C : ℝ, ∀ A, B (eval2 K t) (c A) ≤ C) ∧
  ∀ A : Submodule K W, A ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ w, w ∉ A ∧
    B (eval2 K t) (c ⊤ - c A) ≤ rankDifference A ⊤ * (B (eval2 K t) (c (A ⊔ K ∙ w) - c A) + ε)

def AuxPolynomialExistence : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ t x B => ForAllImportedChains L Ω K fun _ σ _ _ _ _ G e M => ∀ (μ : RationalDivisor K)
  (δ T : ℚ), ∑ i, M i = (Fintype.card σ : ℚ) • μ → (∀ i, 0 < B (eval2 K t) (M i - μ) + δ) → 0 ≤ δ → 0 ≤ T →
    2 * Fintype.card σ * (Fintype.card σ + 1) * δ * T < ∑ i, B (M i - μ) (M i - μ) → ∃ m : ℕ, 0 < m ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → AdmissibleAction G e m ((m : ℚ) • (δ • finsetDivisor K ({1, x} : Finset K) - T • eval2 K t - μ)) V φ

def SemistableSlopeInequality : Prop := forAllApproxClosures fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c ch => (∀ A : Submodule K W,
  finrank K W * B (eval2 K t) (c A) ≤ finrank K A * B (eval2 K t) (c ⊤)) → finrank K W * ch ⊤ ≤ B (c ⊤) (c ⊤)

def Count2 : Prop := ∀ a b c u v C : ℝ, 0 < 3 * a + c → 0 < u → v < u → ∃ m k : ℕ, 0 < m ∧ k ≤ m ∧ ∃ s : ℝ,
  (s = 1 ∨ s = -1) ∧ (∀ j : ℕ, j ≤ k → C ≤ s * m * u + (2 * j - m) * v) ∧ C * (m + 1) * (k + 1) <
    ∑ j ∈ Finset.range (k + 1), (m ^ 2 * a + 2 * s * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c)

def RankTwoAuxPolynomial : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ t _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : MonomialOrd (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, varPrecedes o 0 1 → IsLeadingDivisorBasis L Ω o G e M → ∀ X,
  0 < B (eval2 K t) X → B (eval2 K t) (M 1 - M 0) < 2 * B (eval2 K t) X → 0 < 12 * B X X + B (M 1 - M 0) (M 1 - M 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ X', (X' = X ∨ X' = -X) ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → AdmissibleAction G e m ((m : ℚ) • (X' - (1 / 2 : ℚ) • (M 0 + M 1))) V φ

def RankTwoLineSubspaces : Prop := forAllApproxClosures fun L Ω K W _ _ _ _ _ _ _ t _ B _ _ c ch => ∀ X, finrank K W = 2 → 0 < B (eval2 K t) X →
  B (c ⊤) (c ⊤) - 2 * ch ⊤ < 12 * B X X → ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, finrank K (l i) = 1) ∧
    (Vojta L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X)) ∨
      Vojta L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ + X)))

def LineSubspaceNegativity : Prop := forAllApproxClosures fun L Ω K W _ _ _ _ _ _ _ t x B G D c _ => HasUniformBoxBound L t x G D → ∀ (l : Submodule K W) P,
  finrank K l = 1 → Vojta L Ω (c l - P) → 0 < B (eval2 K t) P → B P P ≤ 0

def TopDegreeMaximality : Prop := forAllApproxClosures fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c _ => ∀ (ρ : ℕ) (e : Basis (Fin ρ) K W) M H,
  IsCompatible6 L Ω G e M → (∀ i, 0 ≤ B H (M i - D)) → (∀ E, Vojta L Ω E → 0 ≤ B H E) → ∀ A, B H (c A) ≤ B H (c ⊤)

def FlagCharacterization : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W) (o : MonomialOrd (Fin ρ)) M, (∀ i j, varPrecedes o i j ↔ i < j) →
    (IsDominatingDivisorFamily L Ω G e M ↔ IsLeadingDivisorBasis L Ω o G e M) ∧ (IsLeadingDivisorBasis L Ω o G e M → Submodule.span K (G : Set W) = ⊤)

def PositivityReduction : Prop := ExistLexOrders → NonzeroSectionExists → PositiveImpliesEffective
def HodgeIndexReduction : Prop := IntersectionPairingAxioms → PositiveImpliesEffective → HodgeIndexProperty
def ProjectionTransportReduction : Prop := Sub → ProjectionStepTransport
def ExchangeInvarianceReduction : Prop := ExistLexOrders → ProjectionStepTransport → LeadingDivisorSumInvariance → SelfIntersectionMinimality → ExchangeInvariance
def ApproxClosureReduction2 : Prop := ForwardStepUnique → ExchangeInvariance → ApproxClosureExists2
def ApproxClosureReduction : Prop := ProjectionStepTransport → ApproxClosureExists
def FlagSumFormulaStatement : Prop := FlagSumFormula
def GradedFlagStatement : Prop := EffectiveDivisorHeightBound
def PairingMeanReduction : Prop := Base → CurveDivisorFacts → UniformRepresentability → PairingMeanFormula
def GenericSequenceReduction : Prop := Base → CoefficientNormProperties → ForwardStepUnique → PairingMeanFormula → IsGenericCurve
def GrowthRateReduction : Prop := Base → CoefficientNormProperties → IsGenericCurve → GrowthRateBound
def AuxPolynomialReduction : Prop := IntersectionPairingAxioms → MonomialMomentIdentity → NonzeroSectionExists → AuxPolynomialExistence
def SemistableInequalityReduction : Prop := IntersectionPairingAxioms → ExistLexOrders → ForwardStepUnique → EffectiveDivisorHeightBound → FlagSumFormula → GrowthRateBound → EffectiveDegreeBound → AuxPolynomialExistence → SemistableSlopeInequality
def CountingPrinciple : Prop := Count2
def RankTwoPolynomialReduction : Prop := Count2 → NonzeroSectionExists → RankTwoAuxPolynomial
def RankTwoLineReduction : Prop := ExistLexOrders → ForwardStepUnique → EffectiveDivisorHeightBound → FlagSumFormula → GrowthRateBound → BranchFactorization → RankTwoAuxPolynomial → RankTwoLineSubspaces
def LineNegativityReduction : Prop := ForwardStepUnique → PositiveImpliesEffective → LineSubspaceNegativity
def TopDegreeReduction : Prop := ForwardStepUnique → TopDegreeMaximality
def FlagCharacterizationStatement : Prop := FlagCharacterization
def LeadingDivisorReduction : Prop := ExistLexOrders → ForwardStepUnique → FlagCharacterization → LeadingDivisorExistence
def QuadraticBoundAssembly : Prop := TopCharacteristicQuadraticBound → IntersectionPairingAxioms → HodgeIndexProperty → ExistLexOrders → ForwardStepUnique → FlagCharacterization → ApproxClosureExists2 → ApproxClosureExists → FlagSumFormula → GrowthRateBound →
  SemistableSlopeInequality → RankTwoLineSubspaces → LineSubspaceNegativity → TopDegreeMaximality → LeadingDivisorQuadraticBound

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
