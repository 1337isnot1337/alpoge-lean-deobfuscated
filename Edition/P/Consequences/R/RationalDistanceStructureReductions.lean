/- Reading edition
Formulates reductions from height inequalities and uniform curve bounds to a line or
circle containing all but four points of sufficiently large planar rational distance sets.
-/

module
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants
public import P.Consequences.U.UniformHyperellipticReductions
public import P.Consequences.P.PolynomialValuesAndRationalDistanceReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.ConjugateSquareBounds
open NumberField IsDedekindDomain Module Real StatementData IntermediateField
open ArithmeticResults.Curves2 ArithmeticResults.QuadraticModelGenusFormula

def RationalDistanceStructureBound : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def GeneralPositionCardinalityBound : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def IntegralAndThueCorollaries : Prop := VojtaTypeInequality sharpError → UniformHyperellipticBound → DegreeUniformPlaceBound → RationalDistanceStructureBound ∧ GeneralPositionCardinalityBound

section Defs
variable {K : Type} [Field K] [NumberField K]

def HasRationalSquareNormDifferences3 (σ : K ≃ₐ[ℚ] K) (S : Set K) : Prop := ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, (z - w) * σ (z - w) = (q : K) ^ 2

def BoundedBilinearIntersections (σ : K ≃ₐ[ℚ] K) (S : Set K) (B : ℕ) : Prop := ∀ a b c d : K, (a, b, c, d) ≠ (0, 0, 0, 0) →
  {z ∈ S | a * z * σ z + b * z + c * σ z + d = 0}.encard ≤ B

def crossRatio2 (a b c z : K) : K := (a - c) * (z - b) / ((a - b) * (z - c))

def mass2 {N : ℕ} (e e' : Fin N → K) (Q : HeightOneSpectrum (𝓞 K) → Prop) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : IsGoodPlace e v ∧ IsGoodPlace e' v ∧ Q v), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ K

def heightMinusMass {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ := normalizedLogHeight (invDiffVector e x) -
  mass2 e e' fun v => 1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1

def simpleDifferenceMass {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ :=
  mass2 e e' fun v => ∃ a, v.valuation K (x - e a) = WithZero.exp (-1 : ℤ)
end Defs

def QuadraticFieldCardinalityBound : Prop := ∀ B, ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → σ ≠ 1 → HasRationalSquareNormDifferences3 σ S → BoundedBilinearIntersections σ S B → S.encard ≤ N

def CrossRatioNormalizationProperties : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
  a ≠ b → a ≠ c → b ≠ c → Set.InjOn (crossRatio2 a b c) {c}ᶜ ∧
    (∀ z, z ≠ c → ht z ≤ ht (crossRatio2 a b c z) + C * (1 + ht a + ht b + ht c)) ∧
    (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
      crossRatio2 (crossRatio2 a b c a') (crossRatio2 a b c b') (crossRatio2 a b c c') (crossRatio2 a b c z) = crossRatio2 a' b' c' z) ∧
    (a ∈ S → b ∈ S → c ∈ S → HasRationalSquareNormDifferences3 σ S → HasRationalSquareNormDifferences3 σ (crossRatio2 a b c '' (S \ {c}))) ∧
    ∀ B, BoundedBilinearIntersections σ S B → BoundedBilinearIntersections σ (crossRatio2 a b c '' (S \ {c})) B

def ConjugateInterpolationHeightBound : Prop := ∃ C : ℝ, ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∃ C' : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ C * a * (ht z + J) + C'

def SimpleMassEvaluationBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (M : ℕ) (e : Fin M → K) (z : K)
  (P : MvPolynomial (Fin 2) ℤ), (∀ i, IsSquare ((z - e i) * σ (z - e i))) →
    (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) → MvPolynomial.aeval ![z, σ z] P ≠ 0 →
      simpleDifferenceMass e (σ ∘ e) z ≤ ht (MvPolynomial.aeval ![z, σ z] P) + ht z

def CrossRatioHeightSelection : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (e e' : Fin M → K) (x : K), 6 ≤ M →
  DistinctNonzeroRoots e → (∀ a, x ≠ e a) → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ht (crossRatio2 (e a) (e b) (e c) x) ≤ heightMinusMass e e' x + 3 * simpleDifferenceMass e e' x / M + log 2

def SmallExcessPointSelection : Prop := ∀ (M d : ℕ), ∀ η > (0 : ℝ), ∃ (R : ℕ) (C : ℝ), ∀ (K : Type) [Field K] [NumberField K]
  (e e' : Fin M → K) (T : Set K), finrank ℚ K = d → DistinctNonzeroRoots e → DistinctNonzeroRoots e' → R < T.encard →
    ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      heightMinusMass e e' x ≤ η * (ht x + rootHeightSum e + rootHeightSum e' + log |(discr K : ℝ)|) + C

def BoundedCrossRatioConjugateRelation : Prop := ∀ B, ∃ n N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → HasRationalSquareNormDifferences3 σ S → BoundedBilinearIntersections σ S B → N < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
      {z ∈ crossRatio2 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def LocalLaurentSeriesEmbedding : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K)
  (a b : k), importedIsModel G t y → G.evalEval a b = 0 → G.derivative.evalEval a b ≠ 0 →
    ∃ (φ : K →ₐ[k] LaurentSeries k) (s : PowerSeries k), PowerSeries.constantCoeff s = b ∧ φ y = (s : LaurentSeries k) ∧
      φ t = ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)

def GenusLowerBoundOfManyRamifiedFibers : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (A : Finset k),
  IsCurveFunctionField k K → Transcendental k t → 2 * finrank k⟮t⟯ K < A.card →
    (∀ c ∈ A, ∃ (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) ∧ O.valuation y < 1 ∧
      O.valuation (t - algebraMap k K c) < O.valuation y) → 2 ≤ genus2 k K

def SquareRootExtensionGenusBound : Prop := ∀ n, ∃ c : ℕ, ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    importedIsModel G t y → DegreeLe2 G n → DegreeLe2 φ n → IsCurveFunctionField k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) → genus2 k E ≤ c

def CurveSquareDifferenceBound : Prop := ∀ n d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F] (G : Polynomial (Polynomial F))
  (T : Set (F × F)), finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → DegreeLe2 G n →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0) → (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def LargeLineOrCircleExtension : Prop := ∃ B : ℕ, ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → T ⊆ S → B < T.encard →
  (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def CrossRatioSelectionFromSeparation : Prop := SeparationLowerBound → CrossRatioHeightSelection
def SmallExcessFromVojta : Prop := VojtaTypeInequality sharpError → BadPlaceHeightBound → SmallExcessPointSelection
def CrossRatioRelationReduction : Prop := CrossRatioNormalizationProperties → ConjugateInterpolationHeightBound → SimpleMassEvaluationBound → CrossRatioHeightSelection → SmallExcessPointSelection →
  ArithmeticCore.PreperiodicPoints.DiscriminantBoundOfGeneratorHeights → ArithmeticCore.PreperiodicPoints.BoundedHeightFiniteness2 → BoundedCrossRatioConjugateRelation
def GenusLowerBoundOfIntegralBases : Prop := TwoChartIntegralBasisExistence → TraceDualCriterion → DifferentialBasisProperties → GenusLowerBoundOfManyRamifiedFibers
def GenusBoundFromTraceDuality : Prop := TraceDualCriterion → SquareRootExtensionGenusBound
def CurveSquareDifferenceReduction : Prop := LocalLaurentSeriesEmbedding → GenusLowerBoundOfManyRamifiedFibers → SquareRootExtensionGenusBound → DegreeUniformPlaceBound → CurveSquareDifferenceBound
def QuadraticFieldCardinalityReduction : Prop := CrossRatioNormalizationProperties → BoundedCrossRatioConjugateRelation → CurveSquareDifferenceBound → QuadraticFieldCardinalityBound
def LineOrCircleFromHyperellipticBound : Prop := UniformHyperellipticBound → LargeLineOrCircleExtension
def RationalDistanceStructureReduction : Prop := NormalizedRationalDistanceCoordinates → ImaginaryQuadraticFieldRealization → QuadraticFieldCardinalityBound → LargeLineOrCircleExtension → RationalDistanceStructureBound
def GeneralPositionFromStructure : Prop := RationalDistanceStructureBound → GeneralPositionCardinalityBound

end ArithmeticResults.ConjugateSquareBounds
