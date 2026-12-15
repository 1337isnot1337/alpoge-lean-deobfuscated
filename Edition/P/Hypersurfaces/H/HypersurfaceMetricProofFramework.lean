/- Reading edition
Defines matrix, Gram determinant, analytic support and orbit estimates, then assembles
their implications into results on smooth hypersurfaces and hyperbolicity.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs

noncomputable section

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces2.OperatorModel

def exists_bounded_bezout_coefficients {r : ℕ} : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r) where
  toFun T := WithLp.toLp 2 fun q => T q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def FrobeniusMatrixProperties : Prop := ∀ r : ℕ, Function.Bijective (exists_bounded_bezout_coefficients (r := r)) ∧ ∀ Y Z : Matrix (Fin r) (Fin r) ℂ,
  ⟪exists_bounded_bezout_coefficients Y, exists_bounded_bezout_coefficients Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖exists_bounded_bezout_coefficients (Y * Z)‖ ≤ ‖exists_bounded_bezout_coefficients Y‖ * ‖exists_bounded_bezout_coefficients Z‖ ∧ ‖exists_bounded_bezout_coefficients Yᴴ‖ = ‖exists_bounded_bezout_coefficients Y‖ ∧
    ‖exists_bounded_bezout_coefficients (Y * Z)‖ ^ 2 = ∑ j, normSq2 (Y *ᵥ fun i => Z i j) ∧ (∀ β, normSq2 (Y *ᵥ β) ≤ ‖exists_bounded_bezout_coefficients Y‖ ^ 2 * normSq2 β) ∧
      ∀ a : ℝ, (∀ i j, ‖Y i j‖ ≤ a) → ‖exists_bounded_bezout_coefficients Y‖ ≤ r * a

def GramDeterminantProperties : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (p : ℕ) (x : Fin p → V),
  (0 < gramDet x ↔ LinearIndependent ℂ x) ∧ 0 ≤ gramDet x ∧ gramDet x ≤ ∏ a, ‖x a‖ ^ 2 ∧
  (∀ g : Matrix (Fin p) (Fin p) ℂ, gramDet (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * gramDet x) ∧
  (∀ y : Fin p → V, ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ gramDet x * ∏ a, ‖y a‖ ^ 2) ∧
  (0 < gramDet x → ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = gramDet x)

def CommutatorNormCorrection : Prop := ∀ (r : ℕ) (T N U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ), IsApproximateDualMatrixPair T U V ε → Commute T N → 0 ≤ ε →
  ε ≤ 1 → ‖exists_bounded_bezout_coefficients T‖ ≤ 1 →
    ‖exists_bounded_bezout_coefficients (V * N * Uᴴ)‖ ^ 2 ≤ (1 + 6 * ε + 2 * ‖exists_bounded_bezout_coefficients T‖ ^ 4) * ‖exists_bounded_bezout_coefficients N‖ ^ 2 - ‖exists_bounded_bezout_coefficients (Tᴴ * N - N * Tᴴ)‖ ^ 2

def NilpotentCommutatorLowerBound : Prop := ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ)
  (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => exists_bounded_bezout_coefficients (N a)) →
  exists_bounded_bezout_coefficients T ∈ Submodule.span ℂ (Set.range fun a => exists_bounded_bezout_coefficients (N a)) → c * ‖exists_bounded_bezout_coefficients T‖ ^ 2 ≤ ∑ a, ‖exists_bounded_bezout_coefficients (Tᴴ * N a - N a * Tᴴ)‖ ^ 2

def WeightedPairingDeterminantBound : Prop := ∀ (r p : ℕ) (T U V : Matrix (Fin r) (Fin r) ℂ) (N x : Fin p → Matrix (Fin r) (Fin r) ℂ) (ε : ℝ),
  IsApproximateDualMatrixPair T U V ε → (∀ a, Commute T (N a) ∧ ‖exists_bounded_bezout_coefficients (N a)‖ = 1) → 0 ≤ ε → ε ≤ 1 → ‖exists_bounded_bezout_coefficients T‖ ≤ 1 →
    ‖(Matrix.of fun a b => ⟪exists_bounded_bezout_coefficients (N a), exists_bounded_bezout_coefficients (Vᴴ * x b * U)⟫_ℂ).det‖ ^ 2 *
      Real.exp (∑ a, ‖exists_bounded_bezout_coefficients (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 - p * (6 * ε + 2 * ‖exists_bounded_bezout_coefficients T‖ ^ 4)) ≤ gramDet fun b => exists_bounded_bezout_coefficients (x b)

def AnalyticDeterminantSupport : Prop := ∀ (p : ℕ) (m : ℂ → Matrix (Fin p) (Fin p) ℂ) (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ C : ℝ),
  (∀ a b, AnalyticAt ℂ (fun t => m t a b) t₀) → 0 < Ψ t₀ → ‖(m t₀).det‖ ^ 2 = Ψ t₀ →
  (∀ᶠ t in 𝓝 t₀, ∃ m' : Matrix (Fin p) (Fin p) ℂ, (∀ a b, ‖m' a b - m t a b‖ ≤ C * ‖t - t₀‖ ^ 3) ∧
    ‖m'.det‖ ^ 2 * Real.exp (κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t) → HasLogSupport Ψ t₀ κ

def GramSupportFromCommutators : Prop := ∀ (n d r : ℕ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), FormMatrixRepresentation d r θ →
  ∀ (p : ℕ) (Φ : ℂ → ComplexPolynomial n) (ξ : Fin p → ℂ → ComplexPolynomial n) (η : ComplexPolynomial n) (t₀ : ℂ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ) (κ : ℝ),
    IsAnalyticGerm d Φ t₀ → IsSmoothForm2 (Φ t₀) → (∀ a, IsAnalyticGerm d (ξ a) t₀) → HasCoeffDerivAt Φ η t₀ →
    0 < gramDet (fun a => exists_bounded_bezout_coefficients (θ (Φ t₀) (ξ a t₀))) → (∀ a, ‖exists_bounded_bezout_coefficients (N a)‖ = 1 ∧ N a ∈ LinearMap.range (θ (Φ t₀))) →
    ‖(Matrix.of fun a b => ⟪exists_bounded_bezout_coefficients (N a), exists_bounded_bezout_coefficients (θ (Φ t₀) (ξ b t₀))⟫_ℂ).det‖ ^ 2 = gramDet (fun a => exists_bounded_bezout_coefficients (θ (Φ t₀) (ξ a t₀))) →
    κ ≤ ∑ a, ‖exists_bounded_bezout_coefficients ((θ (Φ t₀) η)ᴴ * N a - N a * (θ (Φ t₀) η)ᴴ)‖ ^ 2 →
      HasLogSupport (fun t => gramDet fun a => exists_bounded_bezout_coefficients (θ (Φ t) (ξ a t))) t₀ κ

def ThetaPairingContinuity : Prop := ∀ (n d r : ℕ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), FormMatrixRepresentation d r θ →
  ∀ (T : Type) (l : Filter T) (Φ ξ compositeMap : T → ComplexPolynomial n) (F η η' : ComplexPolynomial n), IsSmoothForm2 F → FormTendsto d l Φ F →
    FormTendsto d l ξ η → FormTendsto d l compositeMap η' →
      Tendsto (fun t => ⟪exists_bounded_bezout_coefficients (θ (Φ t) (ξ t)), exists_bounded_bezout_coefficients (θ (Φ t) (compositeMap t))⟫_ℂ) l (𝓝 ⟪exists_bounded_bezout_coefficients (θ F η), exists_bounded_bezout_coefficients (θ F η')⟫_ℂ)

def EuclideanMetricFromMatrixTheta : Prop := ∀ (n d r : ℕ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), FormMatrixRepresentation d r θ →
  ∃ c, CurvedFormMetric d r c fun F => exists_bounded_bezout_coefficients ∘ₗ θ F

def AnalyticSupportRules : Prop := (∀ (Ψ W : ℂ → ℝ) (t : ℂ) (κ κ' : ℝ), HasLogSupport Ψ t κ → HasLogSupport W t κ' →
    HasLogSupport (fun s => Ψ s * W s) t (κ + κ')) ∧
  (∀ (Ψ : ℂ → ℝ) (t : ℂ) (κ : ℝ), HasLogSupport Ψ t κ → IsLocalMax Ψ t → κ ≤ 0) ∧
  ∀ (t₀ t : ℂ) (R : ℝ), ‖t - t₀‖ < R →
    HasLogSupport (fun s => (R ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) t (-(2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2))

def SchwarzDiskBound : Prop := ∀ (Ψ : ℂ → ℝ) (t₀ : ℂ) (R c : ℝ), 0 < c → ContinuousOn Ψ (Metric.ball t₀ R) →
  (∀ t ∈ Metric.ball t₀ R, 0 < Ψ t → HasLogSupport Ψ t (c * Ψ t)) →
    ∀ t ∈ Metric.ball t₀ R, c * Ψ t ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def Liouville : Prop := ∀ (Ψ : ℂ → ℝ) (B : ℝ), Continuous Ψ → (∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B) →
  (∀ t, 0 < Ψ t → HasLogSupport Ψ t 0) → ∀ s t, Ψ s = Ψ t

variable {n : ℕ}

def HasDiskDerivativeBound (d r : ℕ) (c : ℝ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop :=
  ∀ (Φ : ℂ → ComplexPolynomial n) (η : ComplexPolynomial n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, IsForm2 d (Φ s)) →
    t ∈ Metric.ball t₀ R → HasCoeffDerivAt Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def DiskBoundFromMetric : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  CurvedFormMetric d r c θ → HasDiskDerivativeBound d r c θ

def EntireSubstitutionNormInvariance : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  CurvedFormMetric d r c θ → HasDiskDerivativeBound d r c θ → ∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (F ξ : ComplexPolynomial n),
    (∀ i j, Differentiable ℂ fun t => g t i j) → (∀ t, IsUnit (g t)) → IsForm2 d F → ξ.IsHomogeneous d →
      ‖θ (subst (g 1) F) (subst (g 1) ξ)‖ = ‖θ (subst (g 0) F) (subst (g 0) ξ)‖

def ThetaInnerProductSubstitutionInvariance : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  CurvedFormMetric d r c θ → HasDiskDerivativeBound d r c θ → ∀ (F ξ compositeMap : ComplexPolynomial n) (g : GL (Fin n) ℂ), IsForm2 d F → ξ.IsHomogeneous d →
    compositeMap.IsHomogeneous d → ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val compositeMap)⟫_ℂ = ⟪θ F ξ, θ F compositeMap⟫_ℂ

def SmoothOrbitRelationClosed : Prop := ∀ (n d : ℕ) (Φ : ℕ → ComplexPolynomial n) (g : ℕ → GL (Fin n) ℂ) (F G : ComplexPolynomial n), 3 ≤ d → IsSmoothForm2 F →
  IsSmoothForm2 G → FormTendsto d atTop Φ F → FormTendsto d atTop (fun k => subst (g k).val (Φ k)) G →
    ∃ g₀ : GL (Fin n) ℂ, G = subst g₀.val F

def Lift : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (F : ComplexPolynomial n), 1 ≤ d →
  CurvedFormMetric d r c θ → IsForm2 d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ G ξ : ComplexPolynomial n, G.IsHomogeneous d → size (G - F) < δ →
    ξ.IsHomogeneous d → ∃ Y : Matrix (Fin n) (Fin n) ℂ, size (ξ + ∑ i, ∑ j, Y i j • (X j * pderiv i G)) ≤ C * ‖θ G ξ‖

def LocalOrbitDistanceBound : Prop := ∀ (n d : ℕ) (F : ComplexPolynomial n), 3 ≤ d → IsForm2 d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
  ∀ (Φ : ℂ → ComplexPolynomial n) (a : ℂ) (ρ : ℝ) (g : GL (Fin n) ℂ), IsSmoothFormDisk d Φ → ‖a‖ < 1 → size (subst g.val (Φ 0) - F) ≤ ρ →
    ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖)) < δ →
      ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ a) - F) ≤ ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖))

structure FoundationalLaws : Prop where
  modelBound2 : CommutingPolynomialEvaluation2
  Weighted3 : RapidDecaySpaceExists
  modelInput2 : RapidDecayOperatorsExist
  degreeData2 : CoordActionImpliesAlgebra
  hFour4 : CoordActionImpliesTopology
  LadderCompactness : CoordActionImpliesCompact
  DiagonalCoefficientSums : ModelExistenceStatement
  FermionicMatrices : AnticommRepExists
  operatorChain : CommutingPolynomialEvaluation2 → RapidDecaySpaceExists → RapidDecayOperatorsExist → CoordActionImpliesAlgebra → CoordActionImpliesTopology → CoordActionImpliesCompact → ModelExistenceStatement → AnticommRepExists → ModelsExist2
  hOneLe11 : CutoffCoerciveSurjectivity
  G2 : HodgeDataExistence
  seriesInput : HarmonicTermRecurrenceAndBounds
  harmonicTransfer : HarmonicTermRecurrenceAndBounds → HarmonicTransportExists
  EstimateFacts : HarmonicTermRecurrenceAndBounds → TransportNormUpperBound
  OperatorBounds : HarmonicTermRecurrenceAndBounds → DualTransportErrorBound
  hEstimate14 : FoundationalBounds
  A1 : FoundationalBounds → MultilinearFormRegularity
  A2 : SmoothnessJacobianCriterion
  hHost : FoundationalBounds → SmoothnessJacobianCriterion → SmoothFormPerturbationBound
  form_line_reduction : FoundationalBounds → SmoothnessJacobianCriterion → SmoothFormConnectedness
  LinearSubst : SubstAlgebraLaws
  JacobianTransfer : FoundationalBounds → SubstAlgebraLaws → SubstAnalyticLaws
  CanonicalFormConstruction : SmoothFormPerturbationBound → LowerDegreeGradientBound
  K1 : SmoothnessLaws
  K2 : SmoothnessLaws → LaplacianIdentity
  ProductExpansionNormBounds : SmoothnessLaws → LaplacianIdentity → ModelTwinDiffOperators
  CliffordSums : SmoothnessLaws → OperatorPerturbationIdentities
  delBarIds : ExistsComplexFactorialMomentMeasure
  E2 : SmoothnessLaws → MonomialVacuumInnerProd
  levelEstimates : SmoothnessLaws → PolynomialProjectionApproximation
  operatorBound : SmoothnessLaws → ExistsComplexFactorialMomentMeasure → MonomialVacuumInnerProd → PolynomialProjectionApproximation → PointwiseToOperatorBound
  integralEstimate : SmoothnessLaws → LaplacianIdentity → ModelTwinDiffOperators → LowerDegreeGradientBound → PointwiseToOperatorBound → Applications4
  E6 : SmoothnessLaws → FoundationalBounds → HomogeneousOperatorBounds
  E7 : SmoothnessLaws → ModelTwinDiffOperators → CutoffCoerciveSurjectivity → HodgeDataExistence → ModelHarmonicSplitExists
  hNPos4 : SmoothnessLaws → CommutingPolynomialEvaluation2 → FoundationalBounds → OffTangentKernelVector
  N2 : SmoothnessLaws → CommutingPolynomialEvaluation2 → OffTangentKernelVector → NonTangentKernelSeparation
  T1 : OperatorPerturbationIdentities → SmoothnessJacobianCriterion → NonTangentKernelSeparation → MultiplicationOperatorModel
  hMulLe17 : HarmonicTransportExists → TransportNormUpperBound → DualTransportErrorBound → Frames2
  AuxInequalities : ModelsExist2 → ModelTwinDiffOperators → OperatorPerturbationIdentities → Applications4 → HomogeneousOperatorBounds → ModelHarmonicSplitExists → MultiplicationOperatorModel → Frames2 → FoundationalBounds →
    SmoothFormPerturbationBound → SmoothFormConnectedness → FormMatrixRepExists
  M0 : FrobeniusMatrixProperties
  firstModel : GramDeterminantProperties
  M2 : FrobeniusMatrixProperties → CommutatorNormCorrection
  hCubeMul : FrobeniusMatrixProperties → NilpotentCommutatorLowerBound
  auxRoute : FrobeniusMatrixProperties → GramDeterminantProperties → CommutatorNormCorrection → WeightedPairingDeterminantBound
  analyticSupport : AnalyticDeterminantSupport
  NormBounds5 : FrobeniusMatrixProperties → FoundationalBounds → MultilinearFormRegularity → WeightedPairingDeterminantBound → AnalyticDeterminantSupport → GramSupportFromCommutators
  codeBound : FrobeniusMatrixProperties → FoundationalBounds → MultilinearFormRegularity → ThetaPairingContinuity
  codeBounds : FrobeniusMatrixProperties → FoundationalBounds → GramDeterminantProperties → NilpotentCommutatorLowerBound → GramSupportFromCommutators → ThetaPairingContinuity → EuclideanMetricFromMatrixTheta
  S0 : AnalyticSupportRules
  S1 : AnalyticSupportRules → SchwarzDiskBound
  WeightedMaximum : AnalyticSupportRules → Liouville
  codeSizeRoute : FoundationalBounds → SchwarzDiskBound → DiskBoundFromMetric
  substNorm : FoundationalBounds → SmoothFormPerturbationBound → SubstAlgebraLaws → SubstAnalyticLaws → Liouville → EntireSubstitutionNormInvariance
  SubstitutionInvariance : SubstAlgebraLaws → EntireSubstitutionNormInvariance → ThetaInnerProductSubstitutionInvariance
  OrbitClosedness : FoundationalBounds → SmoothFormPerturbationBound → SubstAlgebraLaws → SubstAnalyticLaws → SmoothOrbitRelationClosed
  TangentLift : FoundationalBounds → SmoothFormPerturbationBound → Lift
  OrbitDistance : FoundationalBounds → SmoothFormPerturbationBound → SubstAlgebraLaws → SubstAnalyticLaws → SmoothOrbitRelationClosed → Lift → ExistsInvariantFormMetric → LocalOrbitDistanceBound
  combine6 : FoundationalBounds → SubstAlgebraLaws → SmoothOrbitRelationClosed → LocalOrbitDistanceBound → Hyperbolic2

theorem FoundationalLaws.smooth_hypersurfaces_result (R : FoundationalLaws) : ExistsInvariantFormMetric := by
  intro n d hd
  have hO := R.hHost R.hEstimate14 R.A2
  have hB := R.K2 R.K1
  have hK := R.ProductExpansionNormBounds R.K1 hB
  have hS := R.CliffordSums R.K1
  have hL := R.A1 R.hEstimate14
  obtain ⟨r, θ, hθ⟩ := R.AuxInequalities (R.operatorChain R.modelBound2 R.Weighted3 R.modelInput2 R.degreeData2 R.hFour4 R.LadderCompactness R.DiagonalCoefficientSums R.FermionicMatrices) hK hS
    (R.integralEstimate R.K1 hB hK (R.CanonicalFormConstruction hO) (R.operatorBound R.K1 R.delBarIds (R.E2 R.K1) (R.levelEstimates R.K1))) (R.E6 R.K1 R.hEstimate14) (R.E7 R.K1 hK R.hOneLe11 R.G2)
    (R.T1 hS R.A2 (R.N2 R.K1 R.modelBound2 (R.hNPos4 R.K1 R.modelBound2 R.hEstimate14))) (R.hMulLe17 (R.harmonicTransfer R.seriesInput) (R.EstimateFacts R.seriesInput) (R.OperatorBounds R.seriesInput)) R.hEstimate14 hO
    (R.form_line_reduction R.hEstimate14 R.A2) n d hd
  obtain ⟨c, hc⟩ := R.codeBounds R.M0 R.hEstimate14 R.firstModel (R.hCubeMul R.M0) (R.NormBounds5 R.M0 R.hEstimate14 hL (R.auxRoute R.M0 R.firstModel (R.M2 R.M0)) R.analyticSupport)
    (R.codeBound R.M0 R.hEstimate14 hL) n d r θ hθ
  have h4 := R.codeSizeRoute R.hEstimate14 (R.S1 R.S0) n d r c _ hc
  exact ⟨r, c, _, hc, h4, R.SubstitutionInvariance R.LinearSubst (R.substNorm R.hEstimate14 hO R.LinearSubst (R.JacobianTransfer R.hEstimate14 R.LinearSubst) (R.WeightedMaximum R.S0)) n d r c _ (by omega) hc h4⟩

theorem FoundationalLaws.hyperbolic (R : FoundationalLaws) : Hyperbolic2 :=
  have hO := R.hHost R.hEstimate14 R.A2
  have hF := R.JacobianTransfer R.hEstimate14 R.LinearSubst
  have hP := R.OrbitClosedness R.hEstimate14 hO R.LinearSubst hF
  R.combine6 R.hEstimate14 R.LinearSubst hP (R.OrbitDistance R.hEstimate14 hO R.LinearSubst hF hP (R.TangentLift R.hEstimate14 hO) R.smooth_hypersurfaces_result)

end SmoothHypersurfaces2.OperatorModel
