/- Reading edition
Defines the statement chain for a theta-function uniformization of a polarized projective
endomorphism, from height and potential laws through local charts and equidistribution to
covering small-point varieties by subspace translates.
-/

import P.AdditionalResults.A.AlgebraicAnalyticPrerequisites
import P.AdditionalResults.T.ThetaUniformizationReductionChain
import P.AdditionalResults.T.TwistedGreenCurrentsAndSmallHeights

set_option autoImplicit false
noncomputable section
namespace Bound2.T
open MvPolynomial MeasureTheory Filter Topology Classical Coordinates4 Bound2.A IntermediateField Metric
open BoundContext (defectIdeal translateWitt embed2)
open Complex (exp I)
open Module (finrank)
open Function (Injective)
open scoped ComplexOrder Matrix

abbrev curry2 {α β γ : Type} (x : α × β → γ) : α → β → γ := Function.curry x
def base_scale_input {κ : Type} [Fintype κ] [DecidableEq κ] {g : ℕ} (v : (κ → ℂ) → Fin g → ℂ) (z : κ → ℂ) : Matrix κ (Fin g) ℂ := fun a i => fderiv ℂ v z (Pi.single a 1) i
section
variable {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AbelianUniformization θ B)
def thetaCone2 : Set (Fin (M + 1) → ℂ) := {x | ∃ z, ∃ c : ℂ, x = c • selectedCoordinates H z}
def restrictToWeightSupport {R : Type} [Zero R] (J : Finset (Fin H.t)) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if ∀ j ∉ J, H.χ i j = 0 then x i else 0
def scale2 {R : Type} [Zero R] (m : Fin H.t → ℤ) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if H.χ i = m then x i else 0
def size2 (j : Fin H.t) (x : Fin (M + 1) → ℂ) : ℝ := Real.log ‖scale2 H (Pi.single j 1) x‖ - Real.log ‖scale2 H 0 x‖
def IsSpannedByLatticePoints (L : Submodule ℂ (V.V H)) : Prop := L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ periodLattice5 H)
def IsLatticePreserving (e : V.V H →ₗ[ℂ] V.V H) : Prop := ∀ l ∈ periodLattice5 H, e l ∈ periodLattice5 H
def IsNormalizedThetaIdeal (p : Ideal (Place2 (Fin (M + 1)))) (r : ℕ) : Prop := CoordIndex p r ∧ ∃ i, ∀ x ∈ zeroLocus6 p, x ∈ thetaCone2 H ∧ x i = 1
def normalizedDifferenceGraph (o : V.V H) (p : Ideal (Place2 (Fin (M + 1)))) (k : Fin (M + 1)) : Set (Fin 3 × Fin (M + 1) → ℂ) :=
  {x | curry2 x ∈ shiftedDifferenceTriples H o ∧ curry2 x 0 ∈ zeroLocus6 p ∧ curry2 x 1 ∈ zeroLocus6 p ∧ x (2, k) = 1}
def LocalRealization {κ : Type} [Fintype κ] (U : Set (κ → ℂ)) (γ : (κ → ℂ) → Fin (M + 1) → ℂ) (v : (κ → ℂ) → V.V H) (a : (κ → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ v U ∧ AnalyticOnNhd ℂ a U ∧ ∀ z ∈ U, a z ≠ 0 ∧ γ z = a z • selectedCoordinates H (v z)
structure NormalizedSmallPoint (A : HeightStructureWithFiniteness) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (x : Fin (M + 1) → Ω) (o : Fin (M + 1)) (e : Fin H.t → Fin (M + 1)) : Prop where
  ho : H.χ o = 0 ∧ x o = 1
  he : ∀ j, H.χ (e j) = Pi.single j 1 ∧ x (e j) ≠ 0
  sub : ∀ y ∈ zeroLocus6 (defectIdeal ℂ x), y ∈ B ∧ ((∀ j, y (e j) ≠ 0) → ∃ p, ∃ c : ℂ, y = c • H.Φ p)
  small : ∀ ε > 0, ∃ᶠ y in gen (defectIdeal ℂ x), logHeight2 A (toConeEndomorphism θ) y < ε
end
abbrev singleMapScaleChain (A : HeightStructureWithFiniteness) {M D : ℕ} (θ : ProjectiveEndomorphism ℂ M D) {ι : Type} (p : Ideal (Place2 ι)) (s : Fin (M + 1) → Place2 ι) := scaleChain A p (fun _ : Unit => toConeEndomorphism θ) fun _ => s
def ForAllAdmissibleSystems (P : ∀ {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, AbelianUniformization θ B → Prop) : Prop := ForAllHomogeneousData fun H => Std H → P H
def ForAllNormalizedSmallPoints (P : ∀ {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AbelianUniformization θ B), HeightStructureWithFiniteness → ∀ {Ω : Type} [Field Ω] [Algebra ℂ Ω],
    (Fin (M + 1) → Ω) → (Fin H.t → Fin (M + 1)) → Prop) : Prop :=
  ForAllAdmissibleSystems fun H => ∀ A (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : _ → Ω) o e, NormalizedSmallPoint H A x o e → P H A x e

def ThetaMapBasicFacts : Prop := ForAllAdmissibleSystems fun H => Differentiable ℂ (selectedCoordinates H) ∧ (∀ z u, scale2 H 0 (H.Φ (z, u)) = selectedCoordinates H z ∧ ∀ j, scale2 H (Pi.single j 1) (H.Φ (z, u)) ≠ 0) ∧
  (∀ l ∈ periodLattice5 H, ∃ b : V.V H →ᵃ[ℂ] ℂ, ∀ z, selectedCoordinates H (z + l) = exp (b z) • selectedCoordinates H z) ∧ (∀ z z' u (c : ℂ), selectedCoordinates H z' = c • selectedCoordinates H z → ∃ u', H.Φ (z', u') = c • H.Φ (z, u)) ∧
  (∃ Γ : Set ((V.V H × V.U H) →ᵃ[ℂ] V.V H × V.U H), Γ.Countable ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ Γ, p' = γ p) ∧
  IsSpannedByLatticePoints H ⊤ ∧ ∀ L, IsSpannedByLatticePoints H L → ∃ K ⊆ (L : Set _), IsCompact K ∧ ∀ v ∈ L, ∃ l ∈ periodLattice5 H, v - l ∈ K
def BasicFactsFromThetaImage : Prop := V.UniformizationBasicFacts → ThetaMapBasicFacts
def ThetaCanonicalHeightLaws : Prop := ForAllAdmissibleSystems fun {_ D θ _} H => (∀ z, ∃ c : ℂ, c ≠ 0 ∧ θ.map_mem2 (selectedCoordinates H z) = c • selectedCoordinates H (H.φ z)) ∧ ∀ A, let η := logHeight2 A (toConeEndomorphism θ)
  (∀ J p, restrictToWeightSupport H J (H.Φ p) ≠ 0 ∧ η (restrictToWeightSupport H J (H.Φ p)) ≤ η (H.Φ p)) ∧ (∀ z, η (selectedCoordinates H (H.φ z)) = D * η (selectedCoordinates H z)) ∧ ∀ z u, η (selectedCoordinates H z) ≤ η (H.Φ (z, u)) ∧
    ∀ u', ((∀ j, IsOfFinOrder (exp (u j - u' j))) → η (H.Φ (z, u)) = η (H.Φ (z, u'))) ∧ ∀ j, A.h ![1, exp (u j - u' j)] ≤ η (H.Φ (z, u)) + η (H.Φ (z, u'))
def ThetaHeightLawsDerivation : Prop := HeightBasicProperties → HeightAndCanonicalHeightLaws → V.UniformizationBasicFacts → ThetaCanonicalHeightLaws
def PositiveQuadraticPotential : Prop := ForAllAdmissibleSystems fun {_ D θ _} H => ∃ q, IsQuadraticPlusAffine q ∧ (∀ z, inducedMap θ.F D (selectedCoordinates H z) = q z) ∧ (∀ v ≠ 0, 0 < complexSymmetricDifference q v) ∧
  ∀ v, Bornology.IsBounded (Set.range (H.φ^[·] v)) → v = 0
def QuadraticPotentialDerivation : Prop := ClosedSetRegularity → ConePotentialAndCharts → V.QuadraticFunctionProperties → ThetaMapBasicFacts → PositiveQuadraticPotential
def ToricLogCoordinateApprox : Prop := ForAllAdmissibleSystems fun {_ D _ _} H => ∃ (κ : V.V H → Fin H.t → ℝ) (c : ℝ), (∀ j, IsQuadraticPlusAffine (κ · j)) ∧ ∀ z, κ (H.φ z) = (D : ℝ) • κ z ∧ κ (I • z) = κ z ∧
  ∀ u j, |size2 H j (H.Φ (z, u)) - ((u j).re - κ z j)| ≤ c
def ToricLogApproxDerivation : Prop := ClosedSetRegularity → ConePotentialAndCharts → V.QuadraticFunctionProperties → V.UniformizationBasicFacts → ThetaMapBasicFacts → ToricLogCoordinateApprox
def RiemannFormExists : Prop := ForAllAdmissibleSystems fun H => ∃ ω : V.V H →ₗ[ℝ] V.V H →ₗ[ℝ] ℝ, (∀ v w, ω (I • v) (I • w) = ω v w) ∧ (∀ v ≠ 0, ω v (I • v) ≠ 0) ∧ ∀ l ∈ periodLattice5 H, ∀ l' ∈ periodLattice5 H, ∃ n : ℤ, ω l l' = n
def RiemannFormDerivation : Prop := ClosedSetRegularity → ThetaMapBasicFacts → PositiveQuadraticPotential → RiemannFormExists
def ProductThetaImageClosed : Prop := ForAllAdmissibleSystems fun {M _ _ _} H => ∀ r n (ψ : Fin n → (Fin r → ℂ) →ᵃ[ℂ] V.V H) (Λ : Set (Fin r → ℂ)), Submodule.span ℝ Λ = ⊤ → (∀ i, ∀ l ∈ Λ, (ψ i).linear l ∈ periodLattice5 H) →
  (∀ v, (∀ i, (ψ i).linear v = 0) → v = 0) → Closed2 Set.univ {x : Fin n × Fin (M + 1) → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * selectedCoordinates H (ψ i z) j}
def ProductImageClosedDerivation : Prop := AnalyticImageProperties → V.DerivativeRankLeImageDimension → ThetaMapBasicFacts → ProductThetaImageClosed
def ThetaImageClosedness : Prop := ForAllAdmissibleSystems fun {M _ _ _} H => (∀ z₀ L, IsSpannedByLatticePoints H L → Closed2 Set.univ {x | ∃ v ∈ L, ∃ c : ℂ, x = c • selectedCoordinates H (z₀ + v)}) ∧ Closed2 Set.univ (thetaCone2 H) ∧ ∀ e e', IsLatticePreserving H e → IsLatticePreserving H e' →
  Closed2 Set.univ {x : Fin 3 × Fin (M + 1) → ℂ | ∃ (z z' : _) (c : Fin 3 → ℂ), curry2 x = ![c 0 • selectedCoordinates H z, c 1 • selectedCoordinates H z', c 2 • selectedCoordinates H (e z - e' z')]}
def ClosureRationalityDerivation : Prop := ThetaMapBasicFacts → ProductThetaImageClosed → ThetaImageClosedness
def TorsionClosureDerivation : Prop := V.UniformizationBasicFacts → InvariantAffineSectionExists → ThetaMapBasicFacts → ThetaCanonicalHeightLaws → PositiveQuadraticPotential → ThetaImageClosedness → DifferenceTriplesUnderConjugation
def GaloisConjugateSetupExists : Prop := ForAllAdmissibleSystems fun {M D θ B} H => AuxiliaryBounds H → ∀ τ : ComplexRingAut, ∃ (θ' : ProjectiveEndomorphism ℂ M D) (H' : AbelianUniformization θ' ((τ ∘ ·) '' B)) (o : _), θ'.F = slotDegree τ θ.F ∧ Std H' ∧ thetaCone2 H' = (τ ∘ ·) '' thetaCone2 H ∧
  ∀ k, (selectedCoordinates H 0 k ≠ 0 → selectedCoordinates H' o k ≠ 0) ∧ ∀ p, p.IsPrime → normalizedDifferenceGraph H' o (conjIdeal τ p) k = (τ ∘ ·) '' normalizedDifferenceGraph H 0 p k
def GaloisConjugateSetupDerivation : Prop := IdealConjugationInvariance → PrimeIdealAndTranscendenceProperties → ThetaMapBasicFacts → DifferenceTriplesUnderConjugation → GaloisConjugateSetupExists
def LocalAnalyticThetaLiftExists : Prop := ForAllAdmissibleSystems fun {M _ _ _} H => ∀ k (γ : (Fin k → ℂ) → Fin (M + 1) → ℂ) s, AnalyticAt ℂ γ s → γ s ≠ 0 → (∀ᶠ z in 𝓝 s, γ z ∈ thetaCone2 H) → ∃ v a, ∃ U ∈ 𝓝 s, LocalRealization H U γ v a
def AnalyticLiftDerivation : Prop := V.EntireMapAnalyticityAndUniqueness → ThetaMapBasicFacts → LocalAnalyticThetaLiftExists
def HeightQuasiParallelogram : Prop := ForAllAdmissibleSystems fun {_ _ θ _} H => ∀ A, let η := fun z => logHeight2 A (toConeEndomorphism θ) (selectedCoordinates H z)
  (∃ c ≥ (0 : ℝ), ∀ z z', η (z - z') ≤ c * (η z + η z')) ∧ ∀ e, IsLatticePreserving H e → ∃ c ≥ (0 : ℝ), ∀ z, η (e z) ≤ c * η z + c
def HeightParallelogramDerivation : Prop := HeightBasicProperties → CanonicalHeightAndIterateProperties → HeightAndCanonicalHeightLaws → FiniteFiberBounds → ThetaMapBasicFacts → ThetaCanonicalHeightLaws → ThetaImageClosedness → HeightQuasiParallelogram

def LocalMeasureDensityFormula : Prop := ForAllAdmissibleSystems fun {M D θ _} H => ∃ h : Matrix (Fin H.g) (Fin H.g) ℂ, h.PosDef ∧ Z.ForAllDimensionData fun {ι _} k Y => ∀ (J : Type) [Fintype J] [Nonempty J] (s : J → Fin (M + 1) → Place2 ι)
  (U : Set (Fin k → ℂ)) γ (v : J → _) (a : J → _), let u := fun i z => inducedMap θ.F D (ev (s i) z); (∀ i, Z.IsAdmissibleWeight4 Y (u i) ∧ LocalRealization H U (ev (s i) ∘ γ) (v i) (a i)) → Z.IsAnalyticParametrization Y U γ →
    let ρ := fun z => K.scaledMixedDiscriminant fun _ => ∑ i, base_scale_input (v i) z * h * (base_scale_input (v i) z)ᴴ; ContinuousOn ρ U ∧ (∀ z, 0 ≤ ρ z) ∧
      ∀ T ⊆ U, MeasurableSet T → (Z.mixedMeasure Y fun (_ : Fin k) z => ∑ i, u i z) (γ '' T) = ∫⁻ z in T, .ofReal (ρ z)
def LocalMeasureDensityDerivation : Prop := ClosedSetRegularity → K.MixedDiscriminantProperties → K.HolomorphicPullbackProperties → K.PlurisubharmonicExamples → K.MeasureStatement → Z.AdmissibleWeightClosure → Z.LocalMeasureComparison → QuadraticHeightLaws → PositiveQuadraticPotential → LocalMeasureDensityFormula
def EquidistributionMeasureExists : Prop := ForAllNontrivialScaleChains fun A _ _ _ _ _ p r C s => HasDominatingPower p (toTensor2 C s 0) → ∃ δ μ, HasAsymptoticDegree (toFamily2 p (toTensor2 C s 0)) r δ ∧ IsEquidistributionLimit A p (scaleChain A p C s) μ
def EquidistributionExistenceDerivation : Prop := GradedSpanGrowth → InvariantMeasureProperties → K.StandardMongeAmpereDensityAndMoments → K.PlurisubharmonicExamples → K.MeasureStatement → EquidistributionMeasureExists
def LimitMeasureFullSupport : Prop := ForAllAdmissibleSystems fun {M _ θ _} H => AuxiliaryBounds H → ForAllDimensionData fun ι _ p _ => ∀ A (s : Fin (M + 1) → Place2 ι) o μ, (∀ x ∈ zeroLocus6 p, ev s x ∈ thetaCone2 H ∧ ev s x o = 1) → HasDominatingPower p s → (singleMapScaleChain A θ p s).NeBot →
  IsEquidistributionLimit A p (singleMapScaleChain A θ p s) μ → ∀ᵐ τ ∂A.P, ∀ O, IsOpen O → (O ∩ zeroLocus6 (conjIdeal τ p)).Nonempty → μ τ O ≠ 0
def FullSupportDerivation : Prop := GenericFilterBasicFacts → IdealConjugationInvariance → jacobianBoundUnderEmbedding → boundedCommonFieldExtension → GradedSpanGrowth → TwistedSumMeasureIdentity → Z.existsUnitJacobianMinor → PrimeIdealAndTranscendenceProperties → LocalChartsInOpenSets → PositiveDefiniteRankGrowthBound → ThetaMapBasicFacts → GaloisConjugateSetupExists → LocalAnalyticThetaLiftExists → LocalMeasureDensityFormula → LimitMeasureFullSupport
def LocalImmersedChartExists : Prop := ForAllAdmissibleSystems fun H => ∀ p r o k, IsNormalizedThetaIdeal H p r → selectedCoordinates H o k ≠ 0 → ∃ (c : Fin r → ℂ) (e : ℝ) (γ v a : _), 0 < e ∧ Z.IsAnalyticParametrization (zeroLocus6 p) (ball c e) γ ∧ LocalRealization H (ball c e) γ v a ∧
  ∀ s ∈ ball c e, Injective (fderiv ℂ v s) ∧ ∀ s' ∈ ball c e, selectedCoordinates H (v s - v s' + o) k ≠ 0
def LocalChartDerivation : Prop := GenericFilterBasicFacts → LocalChartsInOpenSets → ThetaMapBasicFacts → LocalAnalyticThetaLiftExists → LocalImmersedChartExists
def DensePairChartExistence : Prop := ForAllAdmissibleSystems fun {M _ _ _} H => ∀ p r o k, IsNormalizedThetaIdeal H p r → selectedCoordinates H o k ≠ 0 → ∃ (U : Set (Fin (r + r) → ℂ)) (Γ : _) (v : Fin 3 → _) (a : Fin 3 → _), K.IsHolomorphicMapInto U Γ (normalizedDifferenceGraph H o p k) ∧ IsConnected U ∧
  Set.InjOn Γ U ∧ (∀ z ∈ U, Injective (fderiv ℂ Γ z)) ∧ (∀ i, LocalRealization H U (fun z => curry2 (Γ z) i) (v i) (a i)) ∧
  (∃ z ∈ U, (base_scale_input (v 2) z).rank ≤ r ∧ ∀ ξ, ξ ᵥ* base_scale_input (v 0) z = 0 → ξ ᵥ* base_scale_input (v 1) z = 0 → ξ = 0) ∧ ∀ g : Place2 (Fin (M + 1) ⊕ Fin (M + 1)),
    (∀ z ∈ U, eval (Sum.elim (curry2 (Γ z) 0) (curry2 (Γ z) 1)) g = 0) → ∀ x ∈ zeroLocus6 p, ∀ x' ∈ zeroLocus6 p, eval (Sum.elim x x') g = 0
def DifferenceChartDerivation : Prop := V.EntireMapAnalyticityAndUniqueness → ThetaMapBasicFacts → LocalImmersedChartExists → DensePairChartExistence
def DifferenceVarietyIdeal : Prop := ForAllAdmissibleSystems fun {M _ _ _} H => ∀ p r k, IsNormalizedThetaIdeal H p r → selectedCoordinates H 0 k ≠ 0 → ∃ P : Ideal (Place2 (Fin 3 × Fin (M + 1))), CoordIndex P (r + r) ∧ zeroLocus6 P = normalizedDifferenceGraph H 0 p k ∧
  HasDominatingPower P (fun i : Fin (M + 1) × Fin (M + 1) => X (0, i.1) * X (1, i.2)) ∧ ∀ T : Set (Fin (M + 1) → ℂ), (∃ᶠ x in gen p, x ∈ T) → ∃ᶠ x in gen P, curry2 x 0 ∈ T ∧ curry2 x 1 ∈ T
def DifferenceIdealDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → DominanceIffAlgebraic → PrimeIdealAndTranscendenceProperties → AlgebraicityOfFiniteFiberImages → AnalyticImageDimensionBound → GenericDensityAndConjugationInvariance → ThetaMapBasicFacts → ThetaImageClosedness → DensePairChartExistence → DifferenceVarietyIdeal
def differenceSlotMap (b : ℕ) : Fin 2 ⊕ Fin b → Fin 3 := Sum.elim Fin.castSucc fun _ => 2
def DegreeGrowthPolynomialBound : Prop := ForAllAdmissibleSystems fun {M D θ _} H => ∀ p r o k (P : Ideal (Place2 (Fin 3 × Fin (M + 1)))) (δ : ℕ → ℕ) (μ : Measure (Fin 3 × Fin (M + 1) → ℂ)), IsNormalizedThetaIdeal H p r → selectedCoordinates H o k ≠ 0 → CoordIndex P (r + r) → zeroLocus6 P = normalizedDifferenceGraph H o p k →
  let u := fun i (z : Fin 3 × Fin (M + 1) → ℂ) => inducedMap θ.F D (curry2 z i); (∀ i, Z.IsAdmissibleWeight4 (zeroLocus6 P) (u i)) →
  (∀ b, (Z.mixedMeasure (zeroLocus6 P) fun (_ : Fin (r + r)) z => ∑ i, u (differenceSlotMap b i) z) = δ b • μ) → ∃ c : ℝ, ∀ b : ℕ, δ b ≤ c * (b + 1) ^ r
def DegreeGrowthDerivation : Prop := GenericFilterBasicFacts → PrimeIdealAndTranscendenceProperties → AnalyticImageDimensionBound → PositiveDefiniteRankGrowthBound → LocalMeasureDensityFormula → DensePairChartExistence → DegreeGrowthPolynomialBound
def SmallPointsDifferenceDimension : Prop := ForAllAdmissibleSystems fun {M _ θ _} H => AuxiliaryBounds H → ∀ A p r k, IsNormalizedThetaIdeal H p r → selectedCoordinates H 0 k ≠ 0 → (∀ ε > 0, ∃ᶠ y in gen p, logHeight2 A (toConeEndomorphism θ) y < ε) →
  ∃ Q : Ideal (Place2 (Fin (M + 1))), ∃ j ≤ r, CoordIndex Q j ∧ ∀ x ∈ normalizedDifferenceGraph H 0 p k, curry2 x 2 ∈ zeroLocus6 Q
def DifferenceDimensionDerivation : Prop := GenericFilterBasicFacts → IdealConjugationInvariance → jacobianBoundUnderEmbedding → boundedCommonFieldExtension → GradedSpanGrowth → ScaleChainInvariantUnderReindexing → TwistedSumMeasureIdentity → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → EquidistributionMeasureExists → GaloisConjugateSetupExists → HeightQuasiParallelogram → DifferenceVarietyIdeal → DegreeGrowthPolynomialBound → SmallPointsDifferenceDimension
def LinearSubspaceInsideVariety : Prop := ForAllAdmissibleSystems fun {M _ _ _} H => ∀ p r k (Q : Ideal (Place2 (Fin (M + 1)))) j (S : Set (Fin (M + 1) → ℂ)), IsNormalizedThetaIdeal H p r → selectedCoordinates H 0 k ≠ 0 → j ≤ r → CoordIndex Q j → (∀ x ∈ normalizedDifferenceGraph H 0 p k, curry2 x 2 ∈ zeroLocus6 Q) → IsConeVariety S → zeroLocus6 p ⊆ S →
  ∃ (z₀ : _) (L : Submodule ℂ (V.V H)), finrank ℂ L = r ∧ (∀ v ∈ L, selectedCoordinates H (z₀ + v) ∈ S) ∧ ∃ᶠ y in gen p, y ∈ co ((selectedCoordinates H <| z₀ + ·) '' L)
def LinearSubspaceDerivation : Prop := GenericFilterBasicFacts → V.EntireMapAnalyticityAndUniqueness → AnalyticImageDimensionBound → ThetaMapBasicFacts → LocalImmersedChartExists → LinearSubspaceInsideVariety
def SubspaceIsLatticeSpanned : Prop := ForAllAdmissibleSystems fun {M _ _ _} H => ∀ (S : Set (Fin (M + 1) → ℂ)) z₀ (L : Submodule ℂ (V.V H)), IsConeVariety S → (∀ v ∈ L, selectedCoordinates H (z₀ + v) ∈ S) → dim S ≤ finrank ℂ L + 1 → IsSpannedByLatticePoints H L
def LatticeSpannedDerivation : Prop := LatticeSpanOrLargerSubspaceInClosure → V.AlgebraicDimensionProperties → V.EntireMapAnalyticityAndUniqueness → V.DerivativeRankLeImageDimension → ThetaMapBasicFacts → SubspaceIsLatticeSpanned
def TorsionPointOfArbitrarilySmallHeight : Prop := ForAllAdmissibleSystems fun {_ _ θ _} H => ∀ A z₀ L, IsSpannedByLatticePoints H L → (∀ ε > 0, ∃ v ∈ L, logHeight2 A (toConeEndomorphism θ) (selectedCoordinates H (z₀ + v)) < ε) → ∃ v ∈ L, V.IsTorsionModuloLattice H (z₀ + v)
def AlgebraicTranslateDerivation : Prop := CanonicalHeightAndIterateProperties → HeightAndCanonicalHeightLaws → V.LatticeEndomorphismFiniteIndex → V.UniformizationBasicFacts → SubspaceGeometryProperties → ThetaCanonicalHeightLaws → PositiveQuadraticPotential → RiemannFormExists → HeightQuasiParallelogram → TorsionPointOfArbitrarilySmallHeight
def SmallPointVarietyIsCoset : Prop := ForAllAdmissibleSystems fun {_ _ θ _} H => AuxiliaryBounds H → ∀ A S, S ⊆ thetaCone2 H → IsConeVariety S → hasDenseSmallPoints A θ S →
  ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)), V.IsTorsionModuloLattice H z₀ ∧ IsSpannedByLatticePoints H L ∧ dim S = finrank ℂ L + 1 ∧ S = co ((selectedCoordinates H <| z₀ + ·) '' L)
def SmallPointCosetDerivation : Prop := HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → ProjectiveGenericPointCorrespondence → ThetaImageClosedness → SmallPointsDifferenceDimension → LinearSubspaceInsideVariety → SubspaceIsLatticeSpanned → TorsionPointOfArbitrarilySmallHeight → SmallPointVarietyIsCoset

def ThetaProjectionAndRatioAlgebraicity : Prop := ForAllNormalizedSmallPoints fun H _ _ _ _ x e => NonvanishingLocus (scale2 H 0 x) ⊆ thetaCone2 H ∧ ∀ i, IsAlgebraicallyClosedUnderAction (Set.range (scale2 H 0 x)) {x i / ∏ j, x (e j) ^ H.χ i j}
def ToricFiberClosureDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → AlgebraicityOfFiniteFiberImages → ProjectiveGenericPointCorrespondence → ThetaMapBasicFacts → ThetaImageClosedness → ThetaProjectionAndRatioAlgebraicity
def ProjectionSmallnessTransfer : Prop := ForAllNormalizedSmallPoints fun {_ _ θ _} H A _ _ _ x _ => ∀ J, IsAlgebraicallyClosedUnderAction (Set.range (restrictToWeightSupport H J x)) (Set.range x) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ y in gen (defectIdeal ℂ x), logHeight2 A (toConeEndomorphism θ) (restrictToWeightSupport H J y) < δ → logHeight2 A (toConeEndomorphism θ) y < ε
def ProjectionSmallnessDerivation : Prop := GenericFilterBasicFacts → jacobianBoundUnderEmbedding → DominanceIffAlgebraic → ScaleChainInvariantUnderReindexing → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → ThetaCanonicalHeightLaws → ProjectionSmallnessTransfer
def IndependentConjugatesSmall : Prop := ForAllNormalizedSmallPoints fun {M _ _ _} H A _ _ _ x e => ∀ (J : Finset (Fin H.t)) N (k : Type) [Field k] [Algebra ℂ k] (y : Option (Fin N) × Fin (M + 1) → k), IsAlgebraicallyClosedUnderAction (Set.range (restrictToWeightSupport H J x)) (Set.range x) →
  (∀ i, defectIdeal ℂ (curry2 y i) = defectIdeal ℂ x ∧ scale2 H 0 (curry2 y i) = scale2 H 0 (curry2 y none)) →
  AlgebraicIndependent (adjoin ℂ (Set.range (curry2 y none))) (fun i : Fin N × J => y (some i.1, e i.2) / y (none, e i.2)) →
    ∀ ε > 0, ∃ᶠ z in gen (defectIdeal ℂ y), ∀ i j, A.h ![z (some i, e j), z (none, e j)] < ε
def IndependentConjugatesDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → HeightBasicProperties → GenericCompatibilityCriterion → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → ThetaMapBasicFacts → ThetaCanonicalHeightLaws → ProjectionSmallnessTransfer → IndependentConjugatesSmall
def ToricMultiplicativeRelation : Prop := ForAllNormalizedSmallPoints fun H _ _ _ _ x e => ∀ J : Finset (Fin H.t), let a := Set.range (scale2 H 0 x); adjoin ℂ (Set.range x) = ⊤ → AlgebraicIndependent (adjoin ℂ a) (fun j : J => x (e j)) →
  IsAlgebraicallyClosedUnderAction (a ∪ (x ∘ e) '' J) (Set.range x) → ∀ k ∉ J, ∃ n : Fin H.t → ℤ, n k ≠ 0 ∧ (∀ j ∉ J, j ≠ k → n j = 0) ∧ IsAlgebraicallyClosedUnderAction a {∏ j, x (e j) ^ n j}
def MultiplicativeRelationDerivation : Prop := PrimeIdealAndTranscendenceProperties → SmallRatiosMultiplicativelyDependent → IndependentEmbeddingCopies → ProductOneForcesAlgebraic → IndependentConjugatesSmall → ToricMultiplicativeRelation
def OrbitLogCoordinateBound : Prop := ForAllAdmissibleSystems fun {_ _ θ B} H => ∀ τ : ComplexRingAut, ∃ c : ℝ, ∀ x ∈ (τ ∘ ·) '' B, ∀ j, let y := fun l : ℕ => (ev (slotDegree τ θ.F))^[l] x
  (∀ l, scale2 H 0 (y l) ≠ 0 ∧ scale2 H (Pi.single j 1) (y l) ≠ 0) → (∀ᶠ l : ℕ in atTop, |size2 H j (y l)| ≤ l ^ 2) → |size2 H j x| ≤ c
def OrbitLogBoundDerivation : Prop := GenericFilterBasicFacts → IdealConjugationInvariance → NearIdentitySymmetryExtension → V.UniformizationBasicFacts → GenericDensityAndConjugationInvariance → ProjectiveGenericPointCorrespondence → ThetaMapBasicFacts → ToricLogCoordinateApprox → OrbitLogCoordinateBound
def LimitMeasureLogBounded : Prop := ForAllNormalizedSmallPoints fun {_ _ θ _} H A _ _ _ x _ => ∀ μ, IsEquidistributionLimit A (defectIdeal ℂ x) (singleMapScaleChain A θ (defectIdeal ℂ x) X) μ → ∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ,
  scale2 H 0 z ≠ 0 ∧ ∀ j, scale2 H (Pi.single j 1) z ≠ 0 ∧ |size2 H j z| ≤ c
def LogBoundedMeasureDerivation : Prop := GenericFilterBasicFacts → IdealConjugationInvariance → HeightBasicProperties → CanonicalHeightAndIterateProperties → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → V.UniformizationBasicFacts → MeasureGrowthDominationAe → ThetaMapBasicFacts → OrbitLogCoordinateBound → LimitMeasureLogBounded
def NormDominationOfAlmostEverywhereBounds : Prop := ForAllNormalizedSmallPoints fun {M _ θ _} H A _ _ _ x _ => AuxiliaryBounds H → ∀ (κ : Type) [Fintype κ] (α β : κ → Place2 (Fin (M + 1))) k μ, aeval x (β k) ≠ 0 →
  IsAlgebraicallyClosedUnderAction (Set.range (scale2 H 0 x)) (Set.range fun i => aeval x (Sum.elim α β i) / aeval x (β k)) → IsEquidistributionLimit A (defectIdeal ℂ x) (singleMapScaleChain A θ (defectIdeal ℂ x) X) μ →
  (∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ, ‖ev (slotDegree τ α) z‖ ≤ c * ‖ev (slotDegree τ β) z‖) → NormDominatedOn (defectIdeal ℂ x) α β
def NormDominationTransferDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → jacobianBoundUnderEmbedding → DominanceIffAlgebraic → EquidistributionHeightAndPushforward → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → GenericDensityAndConjugationInvariance → ProjectiveGenericPointCorrespondence → ThetaMapBasicFacts → ThetaCanonicalHeightLaws → EquidistributionMeasureExists → LimitMeasureFullSupport → ThetaProjectionAndRatioAlgebraicity → NormDominationOfAlmostEverywhereBounds
def AlgebraicMonomialWeightBound : Prop := ForAllNormalizedSmallPoints fun H _ _ _ _ x e => AuxiliaryBounds H → ∀ n : Fin H.t → ℤ, IsAlgebraicallyClosedUnderAction (Set.range (scale2 H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ c : ℝ, ∀ y ∈ zeroLocus6 (defectIdeal ℂ x), (∀ j, y (e j) ≠ 0) → ∑ j, n j * size2 H j y ≤ c
def MonomialLogBoundDerivation : Prop := GenericFilterBasicFacts → jacobianBoundUnderEmbedding → DominanceIffAlgebraic → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → EquidistributionMeasureExists → ThetaProjectionAndRatioAlgebraicity → LimitMeasureLogBounded → NormDominationOfAlmostEverywhereBounds → AlgebraicMonomialWeightBound
def FiniteExponentialValuesModuloLinearForm : Prop := ForAllNormalizedSmallPoints fun H _ _ _ _ x e => AuxiliaryBounds H → ∀ z₀ (L : Submodule ℂ (V.V H)) (n : Fin H.t → ℤ), (∀ v ∈ L, selectedCoordinates H (z₀ + v) ∈ NonvanishingLocus (scale2 H 0 x)) → IsAlgebraicallyClosedUnderAction (Set.range (scale2 H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ (h : V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ᶠ y in gen (defectIdeal ℂ x), ∀ v ∈ L, ∀ (u : V.U H) (c : ℂ), y = c • H.Φ (z₀ + v, u) → exp (∑ j, n j * u j - h v) ∈ G
def ExpCoordinateFinitenessDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → V.QuadraticFunctionProperties → GenericAlgebraicLiftPolynomial → HolomorphicFamilyEstimates → ProjectiveGenericPointCorrespondence → ThetaMapBasicFacts → ToricLogCoordinateApprox → AlgebraicMonomialWeightBound → FiniteExponentialValuesModuloLinearForm
def OrbitStructureProperties : Prop := ForAllAdmissibleSystems fun {M _ _ _} H => ∀ z₀ L (T : Set (Fin (M + 1) → ℂ)) (R : Set (V.V H × V.U H)), IsSpannedByLatticePoints H L → IsClosed R → (∀ y ∈ T, (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
  ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → (v, u) ∈ R) → ∀ p, H.Φ p ∈ closure T → ∃ v ∈ L, ∃ u, ∃ c : ℂ, H.Φ p = c • H.Φ (z₀ + v, u) ∧ (v, u) ∈ R
def OrbitStructureDerivation : Prop := V.UniformizationBasicFacts → ThetaMapBasicFacts → OrbitStructureProperties
def OpenLiftingOfIndependentCoordinates : Prop := ForAllNormalizedSmallPoints fun H _ _ _ _ x e => ∀ z₀ (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)), NonvanishingLocus (scale2 H 0 x) = co ((selectedCoordinates H <| z₀ + ·) '' L) →
  AlgebraicIndependent (adjoin ℂ (Set.range (scale2 H 0 x))) (fun j : J => x (e j)) → ∀ T ∈ gen (defectIdeal ℂ x), ∃ O : Set (V.V H × V.U H), IsOpen O ∧ (∃ p ∈ O, p.1 ∈ L) ∧
    ∀ p ∈ O, p.1 ∈ L → ∃ (u : V.U H) (c : ℂ), (∀ j ∈ J, u j = p.2 j) ∧ c • H.Φ (z₀ + p.1, u) ∈ T
def OpenFiberDensityDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → V.UniformizationBasicFacts → ProjectiveGenericPointCorrespondence → ThetaMapBasicFacts → OpenLiftingOfIndependentCoordinates
def PreperiodicityOfMatchingProjection : Prop := ForAllNormalizedSmallPoints fun {_ _ θ _} H _ _ _ _ x _ => ∀ J z₀ (u₀ u₁ : V.U H) (L : Submodule ℂ (V.V H × V.U H)), IsAlgebraicallyClosedUnderAction (Set.range (restrictToWeightSupport H J x)) (Set.range x) → H.Φ (z₀, u₁) ∈ θ.preperiodicPoints → (∀ j ∈ J, u₀ j = u₁ j) →
  (∀ v ∈ L, H.Φ ((z₀, u₀) + v) ∈ NonvanishingLocus x) → IsDenseIn {y | ∃ v ∈ L, ∃ c : ℂ, y = c • H.Φ ((z₀, u₀) + v)} (NonvanishingLocus x) → dim (NonvanishingLocus x) = finrank ℂ L + 1 → H.Φ (z₀, u₀) ∈ θ.preperiodicPoints
def PreperiodicityTransferDerivation : Prop := GenericFilterBasicFacts → HeightBasicProperties → CanonicalHeightAndIterateProperties → TorsionImpliesDenseSpecialisations → HeightAndCanonicalHeightLaws → V.UniformizationBasicFacts → ProjectiveGenericPointCorrespondence → ThetaCanonicalHeightLaws → ProjectionSmallnessTransfer → PreperiodicityOfMatchingProjection
def GenericPointStructure : Prop := ForAllNormalizedSmallPoints fun H _ _ _ _ x e => AuxiliaryBounds H → adjoin ℂ (Set.range x) = ⊤ → ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)) (n : Fin H.t → Fin H.t → ℤ) (h : Fin H.t → V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), V.IsTorsionModuloLattice H z₀ ∧ IsSpannedByLatticePoints H L ∧
  NonvanishingLocus (scale2 H 0 x) = co ((selectedCoordinates H <| z₀ + ·) '' L) ∧ AlgebraicIndependent (adjoin ℂ (Set.range (scale2 H 0 x))) (fun j : J => x (e j)) ∧ IsAlgebraicallyClosedUnderAction (Set.range (restrictToWeightSupport H J x)) (Set.range x) ∧
  dim (NonvanishingLocus x) = finrank ℂ L + J.card + 1 ∧ G.Finite ∧ (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) ∧ ∀ᶠ y in gen (defectIdeal ℂ x), (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
    ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → ∀ k ∉ J, exp (∑ j, n k j * u j - h k v) ∈ G
def GenericStructureDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → ProjectiveGenericPointCorrespondence → ThetaMapBasicFacts → ThetaCanonicalHeightLaws → SmallPointVarietyIsCoset → ThetaProjectionAndRatioAlgebraicity → ToricMultiplicativeRelation → FiniteExponentialValuesModuloLinearForm → GenericPointStructure
def SmallPointsCoveredByCosets : Prop := ForAllAdmissibleSystems fun {_ _ θ B} H => AuxiliaryBounds H → ∀ A S, IsConeVariety S → S ⊆ B → (∃ p, H.Φ p ∈ S) → hasDenseSmallPoints A θ S → H.Torsion2 S ∧
  ∃ 𝒜 : Set (AffineSubspace ℂ (V.V H × V.U H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def CosetCoveringDerivation : Prop := GenericFilterBasicFacts → NearIdentitySymmetryExtension → AffineImageClosureDimensionBound → frameReductionExists → V.AlgebraicDimensionProperties → V.EntireMapAnalyticityAndUniqueness → V.UniformizationBasicFacts → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → ExponentRelationLinearization → ProjectiveGenericPointCorrespondence → ThetaMapBasicFacts → OrbitStructureProperties → OpenLiftingOfIndependentCoordinates → PreperiodicityOfMatchingProjection → GenericPointStructure → SmallPointsCoveredByCosets
end Bound2.T
