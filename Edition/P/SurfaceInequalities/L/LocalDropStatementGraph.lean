/- Reading edition
Defines the propositional statements of the local drop argument, such as log summability,
degree bounds, successive minima splitting and pairing bounds, together with the
implication steps that chain them toward the no-concentration result.
-/

import P.SurfaceInequalities.E.ExtensionDataAndLocalConditions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def ForAllNormFamilies (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (r : ℕ),
    (NormalizedPlace L t → (Fin r → Ω) → ℝ≥0) → Prop) : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (r : ℕ)
  (ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0), HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin r → Ω)) → p L Ω t r ν

def MatrixHeightUniformity : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (F : Type) (ρ : ℕ) (d : Finset (GeneratorDatum Ω F ρ)),
  (∃ i ∈ d, i.c ≠ 0) → Submodule.span Ω (hNegS d : Set (Fin ρ → Ω)) = ⊤ → ∃ ν : NormalizedPlace L t → (Fin ρ → Ω) → ℝ≥0,
    HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin ρ → Ω)) ∧ ∀ b v, ν b v ≤ 1 ↔ v ∈ coefficientLattice b.1 d

def DualBoundOfLocalShift : Prop := ForAllNormFamilies fun L Ω _ _ _ t r ν => ∀ κ : Fin r → Ω,
  (∀ b, ∃ c : L, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) → boundedByFiniteCentres ν κ

def MatrixDropDeterminantBounds : Prop := ForAllNormFamilies fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  HasGaloisOrthonormalBasis (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω)) ∧
  IsAdmissiblePlaceFunction (matrixNormDrop ν Ξ) ∧ ∀ b (m m' : Matrix (Fin r) (Fin r) Ω),
    (∀ v, ν b v ≤ 1 → v ∈ Submodule.span b.1.integer (Set.range m)) →
    (∀ j, ν b (m' j) ≤ 1 ∧ ∀ a, b.1 ((Ξ *ᵥ m' j) a) ≤ 1) → m'.det ≠ 0 →
      matrixNormDrop ν Ξ b ≤ size2 (b.1 m'.det) - size2 (b.1 m.det)

def QuotientDegreeLeDropMoment : Prop := ForAllNormFamilies fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  ∀ U ≤ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin, avgLogCovolume (fun b => quotientNorm2 (ν b) Ξ.mulVecLin ⊤) U ≤ mean2 (matrixNormDrop ν Ξ)

def BasisNearDegreeBound : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) (k ε : ℝ), HasGaloisOrthonormalBasis ν W → (∀ U ≤ W, avgLogCovolume ν U ≤ k) → 0 < ε →
    ∃ (n : ℕ) (e : Fin n → V), LinearIndependent Ω e ∧ Submodule.span Ω (Set.range e) = W ∧
      ∑ i, max 0 (flagDegreeIncrement (Ω := Ω) ν e i) ≤ k + ε

def SuccessiveMinimaSplit : Prop := ForAllNormFamilies fun L Ω _ _ _ t r ν => ∀ ε : Matrix (Fin r) (Fin r) Ω, ε.det ≠ 0 →
  (∃ m, IsLowerTriangularAdaptation ν ε m) ∧ ∑ i, flagDegreeIncrement (Ω := Ω) ν ε i = avgLogCovolume ν (⊤ : Submodule Ω (Fin r → Ω)) ∧ ∀ m, IsLowerTriangularAdaptation ν ε m → ∀ i,
    (∀ b, m b i i ≠ 0) ∧ IsAdmissiblePlaceFunction (fun b => -size2 (b.1 (m b i i))) ∧
      mean2 (fun b => -size2 (b.1 (m b i i))) = flagDegreeIncrement (Ω := Ω) ν ε i

def LocalDataApproximation : Prop := ForAllNormFamilies fun L Ω _ _ _ t r ν => ∀ (κ : Fin r → Ω) (ε : ℝ), boundedByFiniteCentres ν κ → 0 < ε →
  ∃ ν' : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0, HasGaloisOrthonormalBasis ν' (⊤ : Submodule Ω (Fin r → Ω)) ∧ ν' ≤ ν ∧ boundedByFiniteCentres ν' κ ∧
    (∀ i, 0 ≤ flagDegreeIncrement (Ω := Ω) ν' (1 : Matrix (Fin r) (Fin r) Ω) i) ∧
    avgLogCovolume ν' (⊤ : Submodule Ω (Fin r → Ω)) ≤ ∑ i, max 0 (flagDegreeIncrement (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε

def dropReduction : Prop := ForAllNormFamilies fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω) (κ : Fin r → Ω) (ε : ℝ),
  (∀ v, Ξ *ᵥ v = 0 → κ ⬝ᵥ v = 0) → boundedByFiniteCentres ν κ → 0 < ε → ∃ (n : ℕ) (π : Matrix (Fin (n + 1)) (Fin r) Ω)
    (κ' : Fin (n + 1) → Ω) (ν' : NormalizedPlace L t → (Fin (n + 1) → Ω) → ℝ≥0), HasGaloisOrthonormalBasis ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ∧
      (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) ∧ κ' ᵥ* π = κ ∧ boundedByFiniteCentres ν' κ' ∧
      (∀ i, 0 ≤ flagDegreeIncrement (Ω := Ω) ν' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i) ∧
      avgLogCovolume ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ≤ mean2 (matrixNormDrop ν Ξ) + ε

def ExistsGeneralCaseBasis : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (r : ℕ) (ν : NormalizedPlace L t → (Fin (r + 1) → Ω) → ℝ≥0)
  (P : Finset (Fin (r + 1) → Ω)) (a : Ω), HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) → a ≠ 0 →
    ∃ ε, ε.det ≠ 0 ∧ IsMinimalModuloInitialRows ν P a ε

def LocalDivisorGeneratorLaws : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K), (∀ D, ∃ u, RepresentsDivisorValuation D V u) ∧
  (∀ D u, RepresentsDivisorValuation D V u → u ≠ 0 ∧ RepresentsDivisorValuation (-D) V u⁻¹ ∧ (∀ u', RepresentsDivisorValuation D V u' ↔ V.valuation u' = V.valuation u) ∧
    ∀ D' u', RepresentsDivisorValuation D' V u' → RepresentsDivisorValuation (D + D') V (u * u') ∧ RepresentsDivisorValuation (D - D') V (u / u')) ∧
  (∀ D u (n : ℕ), (RepresentsDivisorValuation D V u → RepresentsDivisorValuation ((n : ℚ) • D) V (u ^ n)) ∧ (0 < n → RepresentsDivisorValuation ((n : ℚ) • D) V (u ^ n) → RepresentsDivisorValuation D V u)) ∧
  ∀ (ι : Type) [Fintype ι] (s : ι → K) u, s ≠ 0 →
    (RepresentsDivisorValuation (localSelection s) V u ↔ V.valuation u = Finset.univ.sup fun i => V.valuation (s i))

def HeightPairingLowerBound : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) (H N : RationalDivisor K)
  (c : NormalizedPlace L t → Ω), isNef L Ω B H → (∀ b, c b ≠ 0) → IsAdmissiblePlaceFunction (fun b => -size2 (b.1 (c b))) →
  (∀ b V, IsUnitBounded b.1 V → ∀ u, RepresentsDivisorValuation N V u → algebraMap Ω K (c b) / u ∈ V) →
    mean2 (fun b => -size2 (b.1 (c b))) * B H (eval2 K t) ≤ B H N

def LatticeNefBounds : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ B, IsIntersectionPairing L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (r : ℕ) (G : Finset W) (e : Basis (Fin (r + 2)) K W) (M : Fin (r + 2) → RationalDivisor K), IsDominatingDivisorFamily L Ω G e M →
    isNef L Ω B (M (.last _)) ∧ isNef L Ω B (M (.last _) + M (Fin.last r).castSucc)

def DifferentialsSpanOfAlgebraicExtension : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t x : K),
  Algebra.IsAlgebraic k⟮t, x⟯ K → Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} = ⊤

def ValuationExtensionSpanDescent : Prop := ∀ (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K] (V₀ : ValuationSubring K₀),
  ∃ V : ValuationSubring K, V.comap (algebraMap K₀ K) = V₀ ∧ ∀ (Ψ : Finset (K₀ × K₀)) (ω : K₀ × K₀) (c : K),
    ω ≠ 0 → c ≠ 0 → c⁻¹ • Prod.map (algebraMap K₀ K) (algebraMap K₀ K) ω ∈
      Submodule.span V (Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' Ψ) →
        ∃ c₀ : K₀, c₀ ≠ 0 ∧ algebraMap K₀ K c₀ / c ∈ V ∧ c₀⁻¹ • ω ∈ Submodule.span V₀ (Ψ : Set (K₀ × K₀))

def LogDerivativeSpanObstruction : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationPair L t x A A' → ∀ (Ψ : Finset K) (ω : K × K)
  (m : ℕ) (s : K), ω ≠ 0 → 0 < m → s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c : K, c ≠ 0 ∧
    c⁻¹ • ω ∈ Submodule.span V (logDerivativePair A A' '' Ψ) ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

def ForAllTaggedSlots (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (_ : K) (r : ℕ),
    (NormalizedPlace L t → (Fin (r + 1) → Ω) → ℝ≥0) → Finset (Fin (r + 1) → Ω) → Finset (SubFamily K (r + 1)) → RationalDivisor K → RationalDivisor K → RationalDivisor K →
      Prop) : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationPair L t x A A' → ∀ r κ ν P G D baseVec2 orthVec,
  LogarithmicGeneratorData A A' κ ν P G D baseVec2 orthVec → p L Ω K t x r ν P G D baseVec2 orthVec

def GeneratorTransferWithFiberShift : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationPair L t x A A' → ∀ (r n : ℕ) κ
  (ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0) P G (ι : Type) [Fintype ι] (s : ι → K) baseVec2 orthVec, s ≠ 0 →
  LogarithmicGeneratorData A A' κ ν P G (localSelection s) baseVec2 orthVec → ∀ (π : Matrix (Fin n) (Fin r) Ω) κ' (ν' : NormalizedPlace L t → (Fin n → Ω) → ℝ≥0),
  HasGaloisOrthonormalBasis ν' (⊤ : Submodule Ω (Fin n → Ω)) → (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) → κ' ᵥ* π = κ → boundedByFiniteCentres ν' κ' →
    ∃ (P' : _) (G' : _) (k : ℕ), LogarithmicGeneratorData A A' κ' ν' P' G' (localSelection s + (k : ℚ) • eval2 K t) baseVec2 orthVec

def UniformBoxBoundStatement : Prop := ForAllTaggedSlots fun L Ω K _ _ _ _ _ t x r ν P G D baseVec2 orthVec => HasUniformBoxBound L t x G D

def TaggedSpanAndBasis : Prop := ForAllTaggedSlots fun L Ω K _ _ _ _ _ t x r ν P G D baseVec2 orthVec =>
  Submodule.span K (G : Set (SubFamily K (r + 1))) = ⊤ ∧ ∀ ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, ε.det ≠ 0 →
    ∃ e : Basis (Fin (r + 2)) K (SubFamily K (r + 1)), basisExtendsRows ε e

def TriangularGadgetBounds : Prop := ForAllTaggedSlots fun L Ω K _ _ _ _ _ t x r ν P G D baseVec2 orthVec => ∀ ε e m M, basisExtendsRows ε e → IsLowerTriangularAdaptation ν ε m →
  IsDominatingDivisorFamily L Ω G e M → ∀ b V, IsUnitBounded b.1 V → (∀ u, RepresentsDivisorValuation (M (.last _) - D) V u ↔ RepresentsDivisorValuation (baseVec2 - orthVec) V u) ∧
    (∀ (i : Fin (r + 1)) u, (RepresentsDivisorValuation (M i.castSucc - D) V u → algebraMap Ω K (m b i i) / u ∈ V) ∧
      (RepresentsDivisorValuation (orthVec - (M i.castSucc - D)) V u → algebraMap Ω K (m b i i)⁻¹ / u ∈ V)) ∧
    ∀ a, IsMinimalModuloInitialRows ν P a ε → (b.1 a = 1 → RepresentsDivisorValuation orthVec V 1) → ∀ i : Fin r,
      RepresentsDivisorValuation (M i.castSucc.castSucc - D) V (algebraMap Ω K (m b i.castSucc i.castSucc))

def IntersectionSumLowerBound : Prop := ForAllTaggedSlots fun L Ω K _ _ _ _ _ t x r ν P G D baseVec2 orthVec => ∀ B z, IsIntersectionPairing L t x B → IntersectionFormConditions L t B D baseVec2 orthVec z →
  ∀ ε e M, ε.det ≠ 0 → basisExtendsRows ε e → IsDominatingDivisorFamily L Ω G e M →
    B baseVec2 (M (.last _) - D) = B baseVec2 baseVec2 ∧ B (eval2 K t) (M (.last _) - D) = B (eval2 K t) baseVec2 ∧
    (∀ i : Fin (r + 1), B baseVec2 (M i.castSucc - D) = flagDegreeIncrement (Ω := Ω) ν ε i * B (eval2 K t) baseVec2 ∧
      B (eval2 K t) (M i.castSucc - D) = 0) ∧
    ∀ a, IsMinimalModuloInitialRows ν P a ε → (∀ b : NormalizedPlace L t, b.1 a = 1 → ∀ V, IsUnitBounded b.1 V → RepresentsDivisorValuation orthVec V 1) →
      B baseVec2 baseVec2 - 2 * z ≤ ∑ i, B (M i - D) (M i - D)

def SelfIntersectionBoundOfNonnegFlagDegrees : Prop := ForAllTaggedSlots fun L Ω K _ _ _ _ _ t x r ν P G D baseVec2 orthVec => ∀ B z, IsIntersectionPairing L t x B → IntersectionFormConditions L t B D baseVec2 orthVec z →
  (∀ i, 0 ≤ flagDegreeIncrement (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B baseVec2 baseVec2 ≤ avgLogCovolume ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (eval2 K t) baseVec2 + 3 * z

def CoordLatticeNormStep : Prop := GaloisBasis → MatrixHeightUniformity
def LogSummableStep : Prop := GaloisBasis → DualBoundOfLocalShift
def MatrixDropBoundsOfBase : Prop := GaloisBasis → MatrixDropDeterminantBounds
def DegreeBoundStep : Prop := GaloisBasis → MatrixDropDeterminantBounds → QuotientDegreeLeDropMoment
def BasisApproxStep : Prop := GaloisBasis → BasisNearDegreeBound
def MinimaSplitStep : Prop := GaloisBasis → SuccessiveMinimaSplit
def LocalDataApproximationReduction : Prop := GaloisBasis → ProjectiveLineToolkit → SuccessiveMinimaSplit → LocalDataApproximation
def QuotientReductionStep : Prop := GaloisBasis → QuotientDegreeLeDropMoment → BasisNearDegreeBound → LocalDataApproximation → dropReduction
def GeneralCaseStep : Prop := GaloisBasis → ProjectiveLineToolkit → ExistsGeneralCaseBasis
def GenericPointBaseChangeStep : Prop := LocalDivisorGeneratorLaws
def HeightPairingStep : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → HeightPairingLowerBound
def PositivityStep : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → LatticeNefBounds
def DifferentialSpanningStatement : Prop := DifferentialsSpanOfAlgebraicExtension
def ValuationDescentStep : Prop := ValuationExtensionSpanDescent
def SpanObstructionStep : Prop := hasBasicBound.logDifferentialDependence → DifferentialsSpanOfAlgebraicExtension → ValuationExtensionSpanDescent → LogDerivativeSpanObstruction
def ShiftedDivisorStep : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → GeneratorTransferWithFiberShift
def UniformBoxStep : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → LogDerivativeSpanObstruction → UniformBoxBoundStatement
def TaggedBasisStep : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → TaggedSpanAndBasis
def SlotValuationStep : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → TriangularGadgetBounds
def PairingIdentityStep : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → SuccessiveMinimaSplit → HeightPairingLowerBound → LatticeNefBounds → TriangularGadgetBounds → IntersectionSumLowerBound
def SelfIntersectionBoundOfInputs : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → LeadingDivisorExistence → LeadingDivisorQuadraticBound → SuccessiveMinimaSplit → ExistsGeneralCaseBasis → UniformBoxBoundStatement → TaggedSpanAndBasis →
  IntersectionSumLowerBound → SelfIntersectionBoundOfNonnegFlagDegrees

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
