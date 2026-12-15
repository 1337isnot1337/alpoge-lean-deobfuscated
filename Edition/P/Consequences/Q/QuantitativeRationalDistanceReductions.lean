/- Reading edition
Specifies explicit height, interpolation, genus and counting estimates and their
reductions to quantitative structure and cardinality bounds for planar rational distance
sets.
-/

module
public import P.Consequences.R.RationalDistanceStructureReductions
public import P.Consequences.U.UniformCurvePointCountSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticResults.ConjugateSquareBounds
open NumberField Module Real StatementData IntermediateField ArithmeticCore.V.Vojta
open ArithmeticResults.Curves2 ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.RelativeHeightBounds

def RationalDistanceStructureAt (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def GeneralPositionBoundAt (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def QuantitativeIntegralAndThueBounds : Prop := ∀ G G' : ℕ → ℕ, IteratedLift 1 G G' → BoundedDegreeDenseHeightBound G → UniformPointCountBound G →
  UniformAffineZeroCountBound G → RationalDistanceStructureAt (G' 0) ∧ GeneralPositionBoundAt (G' 0)

def ExplicitCrossRatioHeightBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
  ht z ≤ ht (crossRatio2 a b c z) + 10 * (1 + ht a + ht b + ht c)

def ExplicitConjugateInterpolation : Prop := ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 100 * a * (1 + ht z + J)

def QuantitativeSmallExcessSelection (G : ℕ → ℕ) : Prop := ∀ (k M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K)
  (T : Set K), M ≤ k → finrank ℚ K ≤ k → DistinctNonzeroRoots e → DistinctNonzeroRoots e' → G k < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
    heightMinusMass e e' x ≤ (ht x + rootHeightSum e + rootHeightSum e' + log |(discr K : ℝ)|) / (k + 1) + G k

def QuantitativePolynomialCover (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → HasRationalSquareNormDifferences3 σ S → BoundedBilinearIntersections σ S B → G B < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
      (∀ i, P.degreeOf i ≤ G B) ∧ {z ∈ crossRatio2 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ G B

def ExplicitSquareRootGenusBound : Prop := ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    importedIsModel G t y → DegreeLe2 G n → DegreeLe2 φ n → IsCurveFunctionField k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) →
        genus2 k E ≤ (n + 2) ^ 9

def QuantitativeCurveSquareBound (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (P : Polynomial (Polynomial F))
  (T : Set (F × F)), Irreducible P → 2 ≤ P.natDegree → DegreeLe2 P n → (∀ p ∈ T, P.evalEval p.1 p.2 = 0) →
    (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ G (n + finrank ℚ F)

def QuantitativeQuadraticFieldBound (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → HasRationalSquareNormDifferences3 σ S → BoundedBilinearIntersections σ S B → S.encard ≤ G B

def SexticLineOrCircleExtension : Prop := ∀ B : ℕ,
  (∀ f : Polynomial ℚ, f.natDegree = 6 → Squarefree f → (superellipticPoints 2 f).encard ≤ B) →
    ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → T ⊆ S → (B + 3 : ℕ) < T.encard →
      (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
        ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def SmallExcessFromDenseHeight : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → BoundedDegreeDenseHeightBound G → QuantitativeSmallExcessSelection G'
def QuantitativePolynomialCoverReduction : Prop := CrossRatioNormalizationProperties → ExplicitCrossRatioHeightBound → ExplicitConjugateInterpolation → SimpleMassEvaluationBound → CrossRatioHeightSelection →
  ∀ G G' : ℕ → ℕ, Lift G G' → DiscriminantAndHeightCountBound G → QuantitativeSmallExcessSelection G → QuantitativePolynomialCover G'
def ExplicitGenusFromTraceDuality : Prop := TraceDualCriterion → ExplicitSquareRootGenusBound
def QuantitativeCurveSquareReduction : Prop := LocalLaurentSeriesEmbedding → GenusLowerBoundOfManyRamifiedFibers → ExplicitSquareRootGenusBound → ∀ G G' : ℕ → ℕ, Lift G G' →
  UniformPointCountBound G → QuantitativeCurveSquareBound G'
def QuantitativeQuadraticFieldReduction : Prop := CrossRatioNormalizationProperties → ∀ G G' : ℕ → ℕ, Lift G G' → QuantitativePolynomialCover G → QuantitativeCurveSquareBound G →
  QuantitativeQuadraticFieldBound G'
def QuantitativeStructureReduction : Prop := NormalizedRationalDistanceCoordinates → ImaginaryQuadraticFieldRealization → HyperellipticGenusFormula → SexticLineOrCircleExtension →
  ∀ G G' : ℕ → ℕ, Lift G G' → UniformAffineZeroCountBound G → QuantitativeQuadraticFieldBound G → RationalDistanceStructureAt (G' 0)
def GeneralPositionFromStructureAt : Prop := ∀ N, 8 ≤ N → RationalDistanceStructureAt N → GeneralPositionBoundAt N

end ArithmeticResults.ConjugateSquareBounds
