/- Reading edition
Collects lemmas on generic filters, dominance versus algebraicity, volumes equal to field
degrees, fiber counting measures, interpolation determinants and weighted point
approximations, then assembles them into height and selection statements.
-/

import P.AdditionalResults.C.ComplexAutomorphismHeightFramework

set_option autoImplicit false
noncomputable section
namespace Bound2.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

def IsLinearlyIndependentOn {ι : Type} {ρ : ℕ} (β : Fin ρ → Place2 ι) (S : Set (ι → ℂ)) : Prop := ∀ a : Fin ρ → ℂ, (∀ x ∈ S, eval x (∑ i, a i • β i) = 0) → a = 0
def GenericFilterBasicFacts : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (Place2 ι)), (p.IsPrime → (gen p).NeBot ∧ (∀ g, (∀ x ∈ zeroLocus6 p, eval x g = 0) → g ∈ p) ∧ ∀ S,
    (S ∈ gen p ↔ ∃ g ∉ p, ∀ x ∈ zeroLocus6 p, eval x g ≠ 0 → x ∈ S) ∧ ((∃ᶠ x in gen p, x ∈ S) ↔ ∀ g ∉ p, ∃ x ∈ S, x ∈ zeroLocus6 p ∧ eval x g ≠ 0)) ∧
  (∀ ρ (β : Fin ρ → Place2 ι) S, IsLinearlyIndependentOn β S → ∃ x : Fin ρ → ι → ℂ, (∀ i, x i ∈ S) ∧ (Matrix.of fun i => ev β (x i)).det ≠ 0) ∧
  (∀ (κ : Type) (s : κ → Place2 ι) (τ : ComplexRingAut) x, ev (slotDegree τ s) (τ ∘ x) = τ ∘ ev s x) ∧ (IsClosed (zeroLocus6 p) ∧ ∀ τ, zeroLocus6 (conjIdeal τ p) = (τ ∘ ·) '' zeroLocus6 p) ∧
    ∀ (ψ : PolynomialPairTest ι), (∀ τ z, ψ.at τ z ∈ Set.Icc (0 : ℝ) ψ.t) ∧ (∀ τ, Measurable (ψ.at τ)) ∧
    (∀ x, Measurable fun τ : ComplexRingAut => ψ.at τ (τ ∘ x)) ∧ ∀ τ z, ev (slotDegree τ (Sum.elim ψ.a ψ.b)) z ≠ 0 → ContinuousAt (ψ.at τ) z
def jacobianBoundUnderEmbedding : Prop := ∀ (ι : Type) (p : Ideal (Place2 ι)), p.IsPrime → ∀ B L M : CoordinateRingSubspace p, (B ≤ L → Sub B L) ∧ (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M)) ∧
  (Sub B L → ∀ n, Sub (B ^ n) (L ^ n)) ∧ (M ≠ ⊥ → M.FG → Sub B (B * M)) ∧ (∀ n, B.FG → B ^ (n + 1) ≤ L * B ^ n → Sub B L) ∧
  (Sub B L → ∃ N : CoordinateRingSubspace p, N ≠ ⊥ ∧ N.FG ∧ ∀ (j : ℕ) (E : CoordinateRingSubspace p), E.FG → L.FG → Module.finrank ℂ ↥(B ^ j * E) ≤ Module.finrank ℂ ↥(L ^ j * E * N)) ∧
  ∀ (κ κ' : Type) [Finite κ] [Finite κ'] (s : κ → Place2 ι) (s' : κ' → Place2 ι), (toFamily2 p s).FG ∧ (toFamily2 p s = ⊥ ↔ ∀ k, s k ∈ p) ∧ toFamily2 p (fun k : κ × κ' => s k.1 * s' k.2) = toFamily2 p s * toFamily2 p s' ∧
    ∀ (I : Type) [Fintype I] (μ : I → Type) (t : ∀ i, μ i → Place2 ι), toFamily2 p (fun k : ∀ i, μ i => ∏ i, t i (k i)) = ∏ i, toFamily2 p (t i)
def DominanceIffAlgebraic : Prop := ∀ (ι κ κ' Ω : Type) [Finite κ] [Finite κ'] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → Place2 ι) (b : κ' → Place2 ι), (∃ k, aeval y (s k) ≠ 0) →
  let K := IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => aeval y (s k)); let P := ∃ m, Sub (toFamily2 (BoundContext.defectIdeal ℂ y) b) (toFamily2 (BoundContext.defectIdeal ℂ y) s ^ (m + 1))
  (P → ∀ x ∈ BoundContext.embed2 fun k => aeval y (b k), IsAlgebraic K x) ∧ ((∀ k, IsAlgebraic K (aeval y (b k))) → P)
def DominanceTheoryAssembly : Prop := jacobianBoundUnderEmbedding → DominanceIffAlgebraic → boundedCommonFieldExtension
def IsGenericallyFiniteProjectionOfDegree {ι : Type} {r : ℕ} (p : Ideal (Place2 ι)) (q : Fin (r + 1) → Place2 ι) (δ : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), BoundContext.defectIdeal ℂ y = p →
  AlgebraicIndependent ℂ (fun i : Fin r => aeval y (q i.succ) / aeval y (q 0)) ∧ aeval y (q 0) ≠ 0 ∧
    (IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => aeval y (q k))).relfinrank (IntermediateField.adjoin ℂ (Set.range y)) = δ
def VolumeEqualsFieldDegree : Prop := ForAllDimensionData fun ι _ p r => ∀ q : Fin (r + 1) → Place2 ι, HasDominatingPower p q → ∃ δ, HasAsymptoticDegree (toFamily2 p q) r δ ∧ IsGenericallyFiniteProjectionOfDegree p q δ
def GradedSpanGrowthOfJacobianAndVolume : Prop := jacobianBoundUnderEmbedding → ExistsRootOfUnityPerturbedReduction → VolumeEqualsFieldDegree → GradedSpanGrowth
def FiberPrimitiveElementParametrization : Prop := ForAllDimensionData fun ι _ p r => ∀ (q : Fin (r + 1) → Place2 ι) δ, 0 < δ → IsGenericallyFiniteProjectionOfDegree p q δ → ∀ g ∉ p, ∃ (w : Place2 (Fin r)) (χ : Polynomial (Place2 (Fin r))) (a : ι → Polynomial (Place2 (Fin r))),
  w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → (χ.map (eval t)).natDegree = δ ∧ (χ.map (eval t)).Separable ∧ (∀ z ∈ parameterFiber p q t, eval z g ≠ 0) ∧
    Set.BijOn (fun θ i => (a i).eval₂ (eval t) θ / eval t w) {θ | χ.eval₂ (eval t) θ = 0} (parameterFiber p q t)
def FiberCountingMeasureExistence : Prop := ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  (F : X → Set Y) (U : Set X) (δ : ℕ) (ν : Measure X) [IsProbabilityMeasure ν], IsOpen U → ν Uᶜ = 0 → 0 < δ → (∀ t ∈ U, ∃ σ : Fin δ → X → Y, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = F t') → ∃ m : Measure Y, IsProbabilityMeasure m ∧
      (∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ F t).encard ∂ν) ∧ ∀ φ : Y → ℝ, Measurable φ → (∃ c, ∀ y, |φ y| ≤ c) → δ * ∫ y, φ y ∂m = ∫ t, ∑ᶠ y ∈ F t, φ y ∂ν
def PolynomialZeroSetNull2 : Prop := ∀ r (w : Place2 (Fin r)), w ≠ 0 → volume {t : Fin r → ℂ | eval t w = 0} = 0
def FiberCountingOfAuxiliaryFacts : Prop := PolynomialZeroSetNull2 → VolumeEqualsFieldDegree → FiberPrimitiveElementParametrization → FiberCountingMeasureExistence → LocalFiberBranchesAndUniqueCountingMeasure
def LogDetDefectBounds : Prop := ∀ (A : HeightStructureWithFiniteness) ρ (M : Matrix (Fin ρ) (Fin ρ) ℂ), M.det ≠ 0 → let logRatioSum := fun τ : ComplexRingAut => ∑ i, Real.log ‖τ ∘ fun j => M i j‖ - Real.log ‖τ M.det‖
  Integrable logRatioSum A.P ∧ (∀ τ, - Real.log ρ.factorial ≤ logRatioSum τ) ∧ ∫ τ, logRatioSum τ ∂A.P ≤ ∑ i, A.h fun j => M i j
def ExistsGradedFamilyWithSmallGrowth : Prop := ForAllDimensionData fun ι _ p r => ∀ (A : HeightStructureWithFiniteness) (κ : Type) [Fintype κ] (s : κ → Place2 ι), HasDominatingPower p s → ∃ (c : ℕ) (g : Place2 ι) (ρ : ℕ → ℕ) (β : ∀ e, Fin (ρ e) → Place2 ι), g ∉ p ∧
  (∀ e, 0 < ρ e ∧ ρ e ≤ c * (e + 1) ^ r ∧ IsLinearlyIndependentOn (β e) (zeroLocus6 p) ∧ ∀ y ∈ zeroLocus6 p, eval y g ≠ 0 → ev s y ≠ 0 ∧ (ev (β e) y ≠ 0 → A.h (ev (β e) y) ≤ (e + c) * A.h (ev s y) + c)) ∧
  ∀ (B : CoordinateRingSubspace p) (u : ℕ), Sub B (toFamily2 p s ^ u) → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ e : ℕ in atTop, ∀ j : ℕ, (u * j : ℝ) ≤ ε * e →
    (Module.finrank ℂ ↥(B ^ j * toFamily2 p (β e)) : ℝ) ≤ (1 + 2 ^ r * ε) * ρ e
def mixedEvaluationDet {ρ n n' : ℕ} (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (a : Fin n → Fin 2 → ℂ) (β : Fin n → Fin ρ → ℂ) (β' : Fin n' → Fin ρ → ℂ) (c : Fin n' → Fin 2) : ℂ :=
  (Matrix.of fun i k : Fin ρ × Fin 2 => (e i).elim (fun i => β i k.1 * a i k.2) fun j => if k.2 = c j then β' j k.1 else 0).det
def DeterminantFactorHeightBound : Prop := ∀ (A : HeightStructureWithFiniteness) ρ n n' (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') a β β' (b : Fin n' → Fin 2 → ℂ) (Δ : ℂ), Δ ≠ 0 → (∀ j, b j ≠ 0) →
  (∀ c, mixedEvaluationDet e a β β' c = Δ * ∏ j, b j (c j)) → ∑ j, A.h (b j) ≤ ∑ i, (A.h (a i) + A.h (β i)) + ∑ j, A.h (β' j) + Real.log (2 * ρ).factorial
def InterpolationDeterminantFactorization : Prop := ∀ (X : Type) ρ (β : X → Fin ρ → ℂ) (l : X → Fin 2 → ℂ) (S S' : Set X), (∀ x, l x 0 ≠ 0) → let V := Submodule.span ℂ (Set.range fun (k : Fin ρ × Fin 2) x => β x k.1 * l x k.2)
  (∀ f ∈ V, (∀ x ∈ S, f x = 0) → f = 0) → (∀ a : Fin ρ → ℂ, (∀ y ∈ S', ∑ k, a k * β y k = 0) → a = 0) →
  ∃ (n n' : ℕ) (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (x : Fin n → X) (y : Fin n' → X) (Δ : ℂ), n = Module.finrank ℂ V ∧ (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ S') ∧ Δ ≠ 0 ∧
    ∀ c, mixedEvaluationDet e (fun i => ![l (x i) 1, - l (x i) 0]) (β ∘ x) (β ∘ y) c = Δ * ∏ j, l (y j) (c j)
def LinearFormHeightBoundAssembly : Prop := GenericFilterBasicFacts → jacobianBoundUnderEmbedding → HeightBasicProperties → ExistsGradedFamilyWithSmallGrowth → DeterminantFactorHeightBound → InterpolationDeterminantFactorization → GenericHeightComparisonForPairs
def UnitTwistLogNormBound : Prop := ∀ (κ : Type) [Fintype κ] ρ (a : Fin ρ → κ → ℂ), (∀ i, a i ≠ 0) → ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ = 1) ∧ (∀ i, ∑ k, ζ k * a i k ≠ 0) ∧
  ∑ i, Real.log ‖a i‖ ≤ ∑ i, Real.log ‖∑ k, ζ k * a i k‖ + ρ * Fintype.card κ
def LocalLogBoundsOfModelSwapAndTwistBound : Prop := BlockDeterminantProductBound → UnitTwistLogNormBound → GenericPointComparison
def TwoPointDiscrepancyAssembly : Prop := GenericFilterBasicFacts → jacobianBoundUnderEmbedding → HeightBasicProperties → LogDetDefectBounds → ExistsGradedFamilyWithSmallGrowth → GenericPointComparison → TwoPointDiscrepancyBound
def IrreducibleCoverFromFramework : Prop := GenericFilterBasicFacts → HeightBasicProperties → TwoPointDiscrepancyBound → HolomorphicCoordinateHeightComparison
def DiscreteApproximationOfLevelMeasure : Prop := ∀ r (ν : Measure (Fin r → ℂ)) c, LevelFunction ν c → ∃ (T : ℕ → Finset (Fin r → ℂ)) (w : ℕ → (Fin r → ℂ) → NNReal),
  (∀ n, ∀ t ∈ T n, (∀ τ : ComplexRingAut, τ ∘ t ∈ T n ∧ w n (τ ∘ t) = w n t) ∧ ∀ i, ∃ a : ℤ, t i ^ (n + 1) = 2 ^ a) ∧
  (∀ δ > 0, ∀ᶠ n in atTop, ∑ t ∈ T n, w n t * ∑ i, |Real.log ‖t i‖| ≤ c + δ) ∧ ∀ φ : (Fin r → ℂ) → ℝ, (∃ b, ∀ t, |φ t| ≤ b) → (∀ᵐ t ∂ν, ContinuousAt φ t) →
    Tendsto (fun n => ∑ t ∈ T n, w n t * φ t) atTop (𝓝 (∫ t, φ t ∂ν))
def WeightedPointApproximationOfFiberMeasure : Prop := ForAllDimensionData fun ι _ p r => ∀ (q : Fin (r + 1) → Place2 ι) δ ν c (m : ConjugateMeasureFamily ι), HasDominatingPower p q → HasAsymptoticDegree (toFamily2 p q) r δ → LevelFunction ν c → (∀ τ, IsFiberCountingMeasure (conjIdeal τ p) (slotDegree τ q) ν δ (m τ)) →
  ∀ g ∉ p, (∀ τ, m τ (zeroLocus6 (conjIdeal τ p))ᶜ = 0 ∧ m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0) ∧ ∃ (Y : ℕ → Finset (ι → ℂ)) (w : ℕ → (ι → ℂ) → NNReal),
    (∀ n, ∀ y ∈ Y n, y ∈ zeroLocus6 p ∧ eval y g ≠ 0) ∧ Tendsto (fun n => ∑ y ∈ Y n, (w n y : ℝ)) atTop (𝓝 1) ∧
    (∀ A : HeightStructureWithFiniteness, ∀ δ > 0, ∀ᶠ n in atTop, ∑ y ∈ Y n, w n y * A.h (ev q y) ≤ c + δ) ∧
    ∀ (ψ : PolynomialPairTest ι) (τ : ComplexRingAut), Tendsto (fun n => ∑ y ∈ Y n, w n y * ψ.at τ (τ ∘ y)) atTop (𝓝 (∫ z, ψ.at τ z ∂m τ))
def PointApproximationAssembly : Prop := PolynomialZeroSetNull2 → GenericFilterBasicFacts → HeightBasicProperties → IdealConjugationInvariance → LocalFiberBranchesAndUniqueCountingMeasure → FiberCountingMeasureExistence → DiscreteApproximationOfLevelMeasure → WeightedPointApproximationOfFiberMeasure
def FiberSelectionAssembly : Prop := GenericFilterBasicFacts → WeightedPointApproximationOfFiberMeasure → FiberSelectionFromHeightBound
end Bound2.A
