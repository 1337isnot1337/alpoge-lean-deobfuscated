/- Reading edition
Formulates conditions for constructing period representations and transferring regular
form bounds to height bounds with explicit discriminant and logarithmic correction terms.
Warning: `BoundedSeminormKernelGenerators` is an implication between two stated
properties. It constructs no seminorm, no kernel, and no generators.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.G.GeneratedSubgroupHeightBounds
import P.Periods.G.GeneralPipelineStatements
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2
open AbelianVarietyArithmetic Transcendence.K Torsion5 Module NumberField PeriodLatticeRealization PeriodLatticeRealization.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2 (AbelianVariety2 ImportedTopFormModel)
open ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm (ThetaCoverData IsGaloisFixed ValuesConjugate GaloisConjugatePoints base_proof HasIntegralAdditionLaw HeightBelow2)
def levelBound2 (G : ℕ) : ℕ := 4 * (relationDegree2 G 4).factorial
def HeightTransferViaPeriodRepresentation : Prop := ∀ [Algebra Q ℂ] (K L : Ground2) [NumberField K] [NumberField L] (A : AbelianVariety2 K) (W ι : Type) [AddCommGroup W]
  [Fintype ι] (G δ n : ℕ), ThetaCoverData A L W ι G δ n → A.dim ≠ 0 → ∀ (m : ImportedTopFormModel K A.functionField2 A.dim) (H : ℝ), m.Regular2 →
    ArithmeticCore.AbelianHeights2.Neron2.formIdealHeightBound m H → HeightBelow2 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n))
def PeriodSetupWithInertiaControl : Prop := CoordIndex fun {K _ A _} c => ∃ (s : EmbeddingPeriodData c) (z : AlgebraicThetaPoint (8 * A.dim) (levelBound2 (8 * A.dim)) s.k), z.Ω = s.W ∧
  z.i = s.e.comp (algebraMap s.k Q) ∧ ∀ (γ : absoluteGaloisGroup K) (p : ℕ), p.Prime → ¬ p ∣ levelBound2 (8 * A.dim) →
    (∀ (n : ℕ) (P : GeometricPoint2 A), ¬ p ∣ n → n • P = 0 → γ • P = P) → (∀ (n : ℕ) (ζ : Q), ¬ p ∣ n → ζ ^ n = 1 → γ.1 ζ = ζ) → ∀ y ∈ s.k, γ.1 y = y
def DiscriminantBoundOfInertia : Prop := ∀ (K L : Ground2) [NumberField K] [NumberField L] (N : ℕ), K ≤ L → 0 < N →
  (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (γ : Q ≃ₐ[ℚ] Q), (N : 𝓞 K) ∉ w.asIdeal → (∀ x : K, γ x = x) →
    AbelianVariety2.IsInertiaAt2 w γ → ∀ y ∈ L, γ y = y) →
  finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ 2 * finrank ℚ L ^ 2 * Real.log N
def BoundedIntegralThetaChartData : Prop := forNormalizedPoints fun G _ L _ z => ∀ f, NoHomogeneousRelation z.Ω f → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ slotDegree 1 G * finrank ℚ L ^ 12 * (1 + Height.logHeight z.y) ∧ HasIntegralAdditionLaw (levelFourTheta z.Ω) n ∧
    ∃ u₀ l Φ, ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ProjectiveChartBounds (levelFourTheta z.Ω) f L (relationDegree2 G 4) n u₀ l Φ
def EquivariantPeriodProjectionAndLift : Prop := ForAllPeriodSetups fun {K _ A _ _} s => letI := s.e.toAlgebra
  ∃ (χ : V (Fin (8 * A.dim)) →ₗ[ℝ] V (Fin A.dim)) (up : A.points2 (base_proof K) → V (Fin (8 * A.dim))), (∀ a, s.j (χ (up a)) = a) ∧
    Function.Surjective χ ∧ ∀ σ, IsGaloisFixed σ s.k → (∀ b, ∃ b', ValuesConjugate (levelFourTheta s.W) σ b b') ∧
      (∀ b b' c c', ValuesConjugate (levelFourTheta s.W) σ b b' → ValuesConjugate (levelFourTheta s.W) σ c c' → ValuesConjugate (levelFourTheta s.W) σ (b - c) (b' - c')) ∧
      (∀ b b', ValuesConjugate (levelFourTheta s.W) σ b b' → GaloisConjugatePoints (A := A) σ (s.j (χ b)) (s.j (χ b'))) ∧
      ∀ a a', GaloisConjugatePoints σ a a' → ValuesConjugate (levelFourTheta s.W) σ (up a) (up a')
def PeriodRepresentationOfChartBounds : Prop := ForAllPeriodSetups fun {_ _ A _ _} s => letI := s.e.toAlgebra
  ∀ f n, n ≠ 0 → NoHomogeneousRelation s.W f → ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.HasTranscendenceBound (levelFourTheta s.W) (8 * A.dim) → HasIntegralAdditionLaw (levelFourTheta s.W) n →
    (∃ u₀ l Φ, ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ProjectiveChartBounds (levelFourTheta s.W) f s.k (relationDegree2 (8 * A.dim) 4) n u₀ l Φ) →
      Nonempty (ThetaCoverData A s.k (V (Fin (8 * A.dim))) (LayeredIndex (Fin (8 * A.dim)) 4) (8 * A.dim) (relationDegree2 (8 * A.dim) 4) n)
def BoundedSeminormKernelGenerators : Prop := HeightTransferViaPeriodRepresentation → Poly.HeightGapAndSubgroupCount → Poly.ImportedOverGround

end CanonicalHeights2
