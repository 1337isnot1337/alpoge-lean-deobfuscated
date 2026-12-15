/- Reading edition
Defines theta-function, potential, lattice-cocycle and character-splitting conditions for
a uniformized polarized map, and records implications chaining analytic inputs toward
preperiodic density, Galois transport and symmetry extension.
-/

import P.AdditionalResults.T.ThetaEmbeddingHeightStatements
import P.AdditionalResults.E.EquidistributionConstructionAssemblies
import P.AdditionalResults.D.DimensionThetaAndPeriodicityLemmas

set_option autoImplicit false
noncomputable section
namespace Bound2.V
open MvPolynomial Filter Topology Classical Coordinates4 Bound2.A
open Function (Bijective)
open Complex (exp)
open Module (finrank)

def QuadraticFunctionProperties : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), IsQuadraticPlusAffine q → (∀ q' (c c' : ℝ), IsQuadraticPlusAffine q' → IsQuadraticPlusAffine fun z => q z + c * q' z + c') ∧ Continuous q ∧
  (∀ φ : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, IsQuadraticPlusAffine (q ∘ φ)) ∧ (∀ (s : ℝ) v, complexSymmetricDifference q (s • v) = s ^ 2 * complexSymmetricDifference q v) ∧ (∀ b : RealBasis g, (∀ l z, q (z + b l) = q z) → ∀ z, q z = q 0) ∧
  ∀ z v, ∃ a c : ℝ, ∀ s : ℝ, q (z + s • v) = q z + s * a + s ^ 2 * c
def NonzeroThetaHasPsdPotential : Prop := ∀ g b β, ∀ η ∈ automorphicFunctionSpace (g := g) b β, η ≠ 0 → ∃ q, IsQuadraticPlusAffine q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ complexSymmetricDifference q v) ∧
  ∀ v, complexSymmetricDifference q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), (∀ η' ∈ automorphicFunctionSpace b β, ∀ z (s : ℂ), η' (z + s • v) = exp (s * a z + c * s ^ 2) * η' z) ∧
    ∀ z (s : ℂ), (s * a z + c * s ^ 2).re = q (z + s • v) - q z
theorem weaken_existence_conclusion (h : NonzeroThetaHasPsdPotential) : thetaQuadraticGrowthStatement := fun g b β η m n => (h g b β η m n).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, fun v e => (d v e).imp fun _ => .imp fun _ => And.left⟩
def NonvanishingThetaLogIsFlat : Prop := ∀ g b β, ∀ η ∈ automorphicFunctionSpace (g := g) b β, (∀ z, η z ≠ 0) → IsQuadraticPlusAffine (fun z => Real.log ‖η z‖) ∧ ∀ v, complexSymmetricDifference (fun z => Real.log ‖η z‖) v = 0
def EntirePolynomialRootsRepeat : Prop := ForAllAdmissibleData5 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (h : E → ι → ℂ) (Q : Polynomial (Place2 ι)) (W : ℕ → E → ℂ), Differentiable ℂ h → (∀ i, Differentiable ℂ (W i)) →
  (∃ x, Q.map (eval (h x)) ≠ 0) → (∀ i x, Q.eval₂ (eval (h x)) (W i x) = 0) → ∃ i i', i < i' ∧ W i = W i'
def IsExponentialTorsion {t : ℕ} (n : ℕ) (s : Fin t → ℂ) : Prop := ∀ j, exp (n * s j) = 1

section hom
variable {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AbelianUniformization θ B)
abbrev V := Fin H.g → ℂ
abbrev U := Fin H.t → ℂ
def IsProjectivePeriod (l : V H) (a : V H → U H) : Prop := ∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)
def HasExponentialMultiplier (l : V H) (a : V H → U H) (b : V H → ℂ) : Prop := ∀ z u, H.Φ (z + l, u + a z) = exp (b z) • H.Φ (z, u)
def IsIsolatedInProjectiveFiber (p : V H × U H) : Prop := ∀ᶠ p' in 𝓝 p, (∃ c : ℂ, H.Φ p' = c • H.Φ p) → p' = p
def analyticDynamics (p : V H × U H) : V H × U H := (H.φ p.1, (D : ℂ) • p.2)
def associatedRealization (p : V H × (Option (Fin H.t) → ℂ)) : Fin (M + 1) → ℂ := exp (p.2 none) • H.Φ (p.1, p.2 ∘ some)
def ratIndicator (i : Fin (M + 1)) (o : Option (Fin H.t)) : ℤ := o.elim 1 (H.χ i)
def IsTorsionModuloLattice (z : V H) : Prop := ∃ n : ℕ, 0 < n ∧ n • z ∈ periodLattice5 H
variable (q : V H → ℝ) (κ : V H → Fin H.t → ℝ)
def linForm2 (i : Fin (M + 1)) (z : V H) : ℝ := q z - ∑ j, H.χ i j * κ z j
def IsPositiveQuadraticPotential : Prop := IsQuadraticPlusAffine q ∧ (∀ j, IsQuadraticPlusAffine (κ · j)) ∧ (∀ l ∈ periodLattice5 H, ∀ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), HasExponentialMultiplier H l a b → ∀ z, q (z + l) = q z + (b z).re ∧ ∀ j, κ (z + l) j = κ z j + (a z j).re) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ complexSymmetricDifference (linForm2 H q κ i) v) ∧ ∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < complexSymmetricDifference (linForm2 H q κ i) v
def IsDynamicalQuadraticPotential : Prop := IsPositiveQuadraticPotential H q κ ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧ (∀ v, complexSymmetricDifference q (H.φ v) = D * complexSymmetricDifference q v) ∧
  ∀ z u, ∃ c : ℂ, θ.map_mem2 (H.Φ (z, u)) = c • H.Φ (analyticDynamics H (z, u)) ∧ ‖c‖ = Real.exp (D * q z - q (H.φ z))
variable (S : Set (Fin (M + 1) → ℂ)) (p₀ : V H × U H) (L : Submodule ℂ (V H × U H))
def IsDensePreperiodicTranslate : Prop := H.Φ p₀ ∈ θ.preperiodicPoints ∧ IsConeVariety S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧ IsDenseIn {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = finrank ℂ L + 1
def IsIntegralKernelPresentation (L' : Submodule ℂ (V H)) (σ : V H →ₗ[ℂ] U H) {r : ℕ} (N : ℕ) (n m : Fin r → Fin H.t → ℤ) : Prop := 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ z u, (z, u) ∈ L ↔ z ∈ L' ∧ ∀ k, ∑ j, n k j * (u - σ z) j = 0) ∧ finrank ℂ L + r = finrank ℂ L' + H.t
end hom

def PolynomialClosureProperties : Prop := ∀ M (T : Set (Fin (M + 1) → ℂ)), puncturedConeClosure T = polynomialZeroLocus {x | ∃ y ∈ T, ∃ c : ℂ, x = exp c • y} \ {0} ∧ ∀ S, IsConeVariety S → T ⊆ S → puncturedConeClosure T ⊆ S
def UniformizationBasicFacts : Prop := ForAllHomogeneousData fun {_ _ θ B} H => IsEquivariantPeriodicMap H.basis (ratIndicator H) (associatedRealization H) ∧ Set.range (associatedRealization H) = {x | ∃ p, ∃ c : ℂ, c ≠ 0 ∧ x = c • H.Φ p} ∧ polynomialZeroLocus (Set.range (associatedRealization H)) = insert 0 B ∧
  dim (Set.range (associatedRealization H)) = H.g + H.t + 1 ∧ Differentiable ℂ H.Φ ∧ (∀ p, H.Φ p ≠ 0) ∧ (∀ l ∈ periodLattice5 H, H.φ l ∈ periodLattice5 H ∧ ∃ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), HasExponentialMultiplier H l a b) ∧
  (∀ s, IsExponentialTorsion 1 s → HasExponentialMultiplier H 0 (fun _ => s) 0) ∧ (∀ k p, ∃ c : ℂ, c ≠ 0 ∧ θ.map_mem2^[k] (H.Φ p) = c • H.Φ ((analyticDynamics H)^[k] p)) ∧ ∀ x ∈ θ.preperiodicPoints, ∀ c : ℂ, c • x ∈ θ.preperiodicPoints
def UniformizationNondegeneracy : Prop := ForAllHomogeneousData fun H => (∃ p₀, (∀ᶠ p in 𝓝 p₀, IsIsolatedInProjectiveFiber H p) ∧ ∀ v (c : ℂ), fderiv ℂ H.Φ p₀ v = c • H.Φ p₀ → v = 0) ∧
  (∀ (w : U H) (c : ℂ), (∀ i, H.ϑ i ≠ 0 → ∑ j, H.χ i j * w j = c) → w = 0) ∧ Bijective H.φ ∧ Dense {z | ∀ i, H.ϑ i ≠ 0 → H.ϑ i z ≠ 0}
def NondegeneracyFromAnalyticInputs : Prop := EntireMapAnalyticityAndUniqueness → ImageDimensionLeSomeDerivativeRank → HomogeneousMapIntegralLocal → UniformizationBasicFacts → UniformizationNondegeneracy
def AffineProjectivePeriodProperties : Prop := ForAllHomogeneousData fun {_ D _ _} H => ∃ N > 0, ∀ l ∈ periodLattice5 H, ∀ a : V H →ᵃ[ℂ] U H, IsProjectivePeriod H l a → (∃ b : V H →ᵃ[ℂ] ℂ, HasExponentialMultiplier H l a b) ∧
  (∀ a' : V H →ᵃ[ℂ] U H, IsProjectivePeriod H l a' → ∃ s, IsExponentialTorsion N s ∧ ∀ z, a' z = a z + s) ∧ ∃ a' : V H →ᵃ[ℂ] U H, IsProjectivePeriod H (H.φ l) a' ∧ ∀ z, a' (H.φ z) = (D : ℂ) • a z
def LevelCompatibilityFromNondegeneracy : Prop := UniformizationBasicFacts → UniformizationNondegeneracy → AffineProjectivePeriodProperties
def ExistsAdmissiblePotentials : Prop := ForAllHomogeneousData fun H => ∃ q κ, IsPositiveQuadraticPotential H q κ
def AdmissiblePotentialsFromTheta : Prop := QuadraticFunctionProperties → NonzeroThetaHasPsdPotential → UniformizationBasicFacts → UniformizationNondegeneracy → ExistsAdmissiblePotentials
def HolomorphicDynamicsMultiplierExists : Prop := ForAllHomogeneousData fun {_ _ θ _} H => ∃ c : V H → ℂ, Differentiable ℂ c ∧ ∀ z, c z ≠ 0 ∧ ∀ u, θ.map_mem2 (H.Φ (z, u)) = c z • H.Φ (analyticDynamics H (z, u))
def HolomorphicMultiplierFromNondegeneracy : Prop := UniformizationBasicFacts → UniformizationNondegeneracy → HolomorphicDynamicsMultiplierExists
def ExistsEquivariantPotentials : Prop := ForAllHomogeneousData fun H => ∃ q κ, IsDynamicalQuadraticPotential H q κ
def EquivariantPotentialsFromInputs : Prop := QuadraticFunctionProperties → NonvanishingThetaLogIsFlat → UniformizationBasicFacts → AffineProjectivePeriodProperties → ExistsAdmissiblePotentials → HolomorphicDynamicsMultiplierExists → ExistsEquivariantPotentials
def LatticeOrbitDensityAndExpansion : Prop := ForAllHomogeneousData fun {_ D _ _} H => (∀ X : Set (V H), X.Nonempty → (∀ z ∈ X, ∀ l ∈ periodLattice5 H, z + l ∈ X) → (∀ z, H.φ z ∈ X → z ∈ X) → Dense X) ∧
  (∀ m > 0, ∀ z, H.φ^[m] z = z → z = 0) ∧ ∀ z, H.φ z = (D : ℂ) • z → z = 0
def OrbitDensityFromPotentials : Prop := QuadraticFunctionProperties → UniformizationNondegeneracy → ExistsEquivariantPotentials → LatticeOrbitDensityAndExpansion
def WeightDominanceAndLinearApproach : Prop := ForAllHomogeneousData fun H => (∀ z (w : Fin H.t → ℝ) i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j) ∧ ∀ p, Control (ratIndicator H) (associatedRealization H) (H.Φ p)
def WeightDominanceDerivation : Prop := ClosedSetRegularity → UniformizationBasicFacts → UniformizationNondegeneracy → HolomorphicDynamicsMultiplierExists → LatticeOrbitDensityAndExpansion → WeightDominanceAndLinearApproach
def ConeChartsFromPotentials : Prop := ClosedSetRegularity → QuadraticFunctionProperties → UniformizationBasicFacts → UniformizationNondegeneracy → ExistsEquivariantPotentials → WeightDominanceAndLinearApproach → ConePotentialAndCharts
def ProjectiveFibersAreDiscrete : Prop := ForAllHomogeneousData fun H => ∀ p, IsIsolatedInProjectiveFiber H p
def LocalInjectivityEverywhereFromInputs : Prop := HomogeneousMapIntegralLocal → UniformizationBasicFacts → UniformizationNondegeneracy → LatticeOrbitDensityAndExpansion → ProjectiveFibersAreDiscrete
def UniformizationDimensionDerivation : Prop := PolynomialClosureProperties → AlgebraicDimensionProperties → LocalAnalyticFactorizationByRank → DerivativeRankLeImageDimension → EntireMapDimensionFacts → UniformizationBasicFacts → ProjectiveFibersAreDiscrete → AffineImageClosureDimensionBound
def FiniteProjectiveFibersModuloPeriods : Prop := ForAllHomogeneousData fun H => ∀ p₀, ∃ F : Set (V H × U H), F.Finite ∧ ∀ z u (c : ℂ), H.Φ (z, u) = c • H.Φ p₀ →
  ∃ l ∈ periodLattice5 H, ∃ a : V H →ᵃ[ℂ] U H, IsProjectivePeriod H l a ∧ (z + l, u + a z) ∈ F
def FiniteFiberRepresentativesFromInputs : Prop := LocalCompactnessModuloPeriods → UniformizationBasicFacts → WeightDominanceAndLinearApproach → ProjectiveFibersAreDiscrete → FiniteProjectiveFibersModuloPeriods
def QuadraticPeriodCocycle : Prop := ForAllHomogeneousData fun H => ∃ (β : V H →ₗ[ℝ] V H →ₗ[ℝ] U H) (ℓ : V H →ₗ[ℝ] U H) (A : V H →ₗ[ℝ] V H →ₗ[ℂ] U H), ∀ l ∈ periodLattice5 H,
  IsProjectivePeriod H l (fun z => A l z + (β l l + ℓ l)) ∧ ∀ l' ∈ periodLattice5 H, IsProjectivePeriod H 0 fun _ => β l l' + β l' l - A l l'
def QuadraticCocycleFromImageData : Prop := UniformizationBasicFacts → QuadraticPeriodCocycle
def QuadraticPeriodCorrectionExists : Prop := ForAllHomogeneousData fun {_ D _ _} H => ∃ α : V H → U H, (∀ j, IsQuadraticPlusAffine (fun z => (α z j).re) ∧ IsQuadraticPlusAffine fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ periodLattice5 H, ∃ a : V H →ₗ[ℂ] U H, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ periodLattice5 H, ∀ j, IsOfFinOrder (exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ n > 0, ∃ N > 0, ∀ z, n • z ∈ periodLattice5 H → IsExponentialTorsion N (α (H.φ z) - (D : ℂ) • α z) ∧ ∀ l ∈ periodLattice5 H, ∀ a : V H →ᵃ[ℂ] U H, IsProjectivePeriod H l a → IsExponentialTorsion N (α (z + l) - α z - a z)
def NormalizedCocycleFromQuadratic : Prop := LatticeEndomorphismFiniteIndex → UniformizationBasicFacts → AffineProjectivePeriodProperties → LatticeOrbitDensityAndExpansion → QuadraticPeriodCocycle → QuadraticPeriodCorrectionExists
def FrameReductionFromCocycle : Prop := LatticeEndomorphismFiniteIndex → UniformizationBasicFacts → UniformizationNondegeneracy → LatticeOrbitDensityAndExpansion → FiniteProjectiveFibersModuloPeriods → QuadraticPeriodCorrectionExists → frameReductionExists
def ExistsCharacterSplitting : Prop := ForAllHomogeneousData fun H => ∀ S p₀ L, IsDensePreperiodicTranslate H S p₀ L → ∃ L' σ r N, ∃ n m : Fin r → _, IsIntegralKernelPresentation H L L' σ N n m
def CharacterSplittingFromDimension : Prop := PolynomialClosureProperties → AlgebraicDimensionProperties → IntegerAnnihilatorBasis → ExponentialOrbitClosureByRelations → UniformizationBasicFacts → AffineImageClosureDimensionBound → ExistsCharacterSplitting
def ForAllAdmissiblePresentations (P : ∀ {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AbelianUniformization θ B), V H × U H → Submodule ℂ (V H × U H) → Submodule ℂ (V H) →
    (V H →ₗ[ℂ] U H) → ∀ {r : ℕ}, (Fin r → Fin H.t → ℤ) → Prop) : Prop :=
  ForAllHomogeneousData fun H => ∀ S p₀ L L' σ r N (n m : Fin r → _), IsDensePreperiodicTranslate H S p₀ L → IsIntegralKernelPresentation H L L' σ N n m → P H p₀ L L' σ n
def DimensionBoundAndCharacterAlgebraicity : Prop := ForAllAdmissiblePresentations fun H p₀ _ L' σ _ n => dim (puncturedConeClosure ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 ∧
  ∀ k, IsAlgebraicOverCoordinates (fun x : L' × U H × ℂ => exp x.2.2 • H.Φ (p₀ + (x.1.1, x.2.1))) fun x => exp (∑ j, n k j * (x.2.1 - σ x.1) j)
def SplitClosureDimensionFromInputs : Prop := PolynomialClosureProperties → AlgebraicDimensionProperties → EntireMapDimensionFacts → UniformizationBasicFacts → AffineImageClosureDimensionBound → DimensionBoundAndCharacterAlgebraicity
def LatticeSpanOfDimensionBound : Prop := ForAllHomogeneousData fun H => ∀ p₀ (L' : Submodule ℂ (V H)), dim (puncturedConeClosure ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 →
  L'.restrictScalars ℝ ≤ .span ℝ ((L' : Set _) ∩ periodLattice5 H)
def RationalSpanFromDimensionBound : Prop := PolynomialClosureProperties → AlgebraicDimensionProperties → EntireMapAnalyticityAndUniqueness → LatticeSpanOrLargerSubspaceInClosure → UniformizationBasicFacts → AffineImageClosureDimensionBound → LatticeSpanOfDimensionBound
def PreperiodicLiftOfTorsionPoint : Prop := ForAllAdmissiblePresentations fun {_ _ θ _} H p₀ L L' _ _ _ => ∀ z ∈ L', IsTorsionModuloLattice H z → ∃ u, (z, u) ∈ L ∧ ∀ s, ∀ N > 0, IsExponentialTorsion N s → H.Φ (p₀ + (z, u + s)) ∈ θ.preperiodicPoints
def TorsionTranslatesPreperiodic : Prop := QuadraticFunctionProperties → EntirePolynomialRootsRepeat → UniformizationBasicFacts → frameReductionExists → DimensionBoundAndCharacterAlgebraicity → PreperiodicLiftOfTorsionPoint
def GaloisTransportFromSplitting : Prop := EntireMapAnalyticityAndUniqueness → UniformizationBasicFacts → ExistsCharacterSplitting → DimensionBoundAndCharacterAlgebraicity → LatticeSpanOfDimensionBound → PreperiodicLiftOfTorsionPoint → TorsionImpliesDenseSpecialisations
def PeriodAndDimensionDerivation : Prop := AlgebraicDimensionProperties → AffinePeriodsExtendToLattice → ImageDimensionLeSomeDerivativeRank → ZariskiClosureWithinClosure → AnalyticImageProperties
def SymmetryExtensionFromBoundedness : Prop := LocalCompactnessModuloPeriods → ZariskiClosureWithinClosure → UniformizationBasicFacts → NearIdentitySymmetryExtension
def DensePreperiodicAssembly : Prop := GenericFilterBasicFacts → HomogeneousMapIntegralLocal → MaximalSubvarietyIdealCriterion → PreperiodicDensityTransfer → PeriodicPrimeAvoidance → PeriodicSubvarietyPreperiodicPoint → TorsionImpliesDenseSpecialisations → DensePreperiodicFromCondition

theorem all (dot_killing_invariant : GenericFilterBasicFacts) (dom : GenericFilterMapOfRationalEvaluation) (ratData : ClosedSetRegularity) (rat : LatticeSpanOrLargerSubspaceInClosure) (conn : Z.DensePreconnectedPrincipalOpen) (dim : AlgebraicDimensionProperties) (rootData6 : EntireMapAnalyticityAndUniqueness) (fact : EntireMapAnalyticityAndUniqueness → LocalAnalyticFactorizationByRank) (factDim : EntireMapAnalyticityAndUniqueness → AlgebraicDimensionProperties → DerivativeRankLeImageDimension) (hDimensionAux : EntireMapAnalyticityAndUniqueness → AlgebraicDimensionProperties → EntireMapDimensionFacts)
    (existence2 : Z.PrincipalOpenAndNormalizationProperties) (locallyConstantOnPrimes : Z.PrincipalOpenAndNormalizationProperties → GenericOpennessOfAnalyticImmersions) (hSpanBound : AffinePeriodsExtendToLattice)
    (hFactInput : PolynomialBallGrowthBound) (thm : RankBoundsDimDerivation) (hDefiningInput : EntireMapAnalyticityAndUniqueness → ImmersionWitnessCoordinate) (connInput : LocalCompactnessModuloPeriods) (jetComparison : ClosureInclusionDerivation) (sectionBound3 : LatticeEndomorphismFiniteIndex) (rankInput : IntegerAnnihilatorBasis) (char : ExponentialOrbitClosureByRelations) (finitenessFact : HomogeneousMapIntegralLocal) (core : PrimeIdealOfWeightScaling) (norm2 : IntegralExtensionWithGoingDown) (hDomainInput : PreperiodicMinimalPrimesOfMappedIdeal)
    (baseInput4 : PeriodicPrimeDerivation) (hFilterFacts : GenericFilterBasicFacts → InvariantPrimePeriodicDense) (hCombine12 : PreperiodicPointDerivation) (levelBoundTransfer : GenericFilterBasicFacts → PrimeIdealOfWeightScaling → MaximalSubvarietyIdealCriterion) (affineCoordinates4 : GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → PreperiodicDensityTransfer) (hSubringInput : PerturbationWithPrimeHeightBound) (finalStep4 : IterateRepresentationDerivation) (structProps2 : QuadraticFunctionProperties)
    (hStructure10 : QuadraticFunctionProperties → EntireMapAnalyticityAndUniqueness → NonzeroThetaHasPsdPotential) (triv : QuadraticFunctionProperties → NonzeroThetaHasPsdPotential → NonvanishingThetaLogIsFlat) (root : EntireMapAnalyticityAndUniqueness → EntirePolynomialRootsRepeat)
    (zc : PolynomialClosureProperties) (cone : AffinePeriodsExtendToLattice → AlgebraicDimensionProperties → UniformizationBasicFacts) (eventualZero : NondegeneracyFromAnalyticInputs) (grp : LevelCompatibilityFromNondegeneracy) (hConeInput2 : AdmissiblePotentialsFromTheta) (coneBase : HolomorphicMultiplierFromNondegeneracy) (trivialAction : EquivariantPotentialsFromInputs) (hWeightInput5 : OrbitDensityFromPotentials) (hz : WeightDominanceDerivation) (coneInput : ConeChartsFromPotentials) (spanBound2 : LocalInjectivityEverywhereFromInputs) (rk : UniformizationDimensionDerivation)
    (precompBound : FiniteFiberRepresentativesFromInputs) (coneGenerator : QuadraticCocycleFromImageData) (hGroupStep2 : NormalizedCocycleFromQuadratic) (pre : FrameReductionFromCocycle) (hZeroChar : CharacterSplittingFromDimension) (dimBound3 : SplitClosureDimensionFromInputs) (hRationalBound : RationalSpanFromDimensionBound) (hOffdiagInput : TorsionTranslatesPreperiodic) (galoisTransport3 : GaloisTransportFromSplitting) (lieBound : PeriodAndDimensionDerivation)
    (symmetryExt : SymmetryExtensionFromBoundedness) (conv : DensePreperiodicAssembly) : thetaQuadraticGrowthStatement ∧ ConePotentialAndCharts ∧ AffineImageClosureDimensionBound ∧ frameReductionExists ∧ TorsionImpliesDenseSpecialisations ∧ DensePreperiodicFromCondition ∧ AnalyticImageProperties ∧ NearIdentitySymmetryExtension ∧ IterateEndomorphismRepresentation := by
  have fact := fact rootData6
  have hDimensionAux := hDimensionAux rootData6 dim
  have hStructure10 := hStructure10 structProps2 rootData6
  have cone := cone hSpanBound dim
  have thm := thm dim rootData6 fact hFactInput
  have jetComparison := jetComparison dim rootData6 hDimensionAux (locallyConstantOnPrimes existence2) thm (hDefiningInput rootData6) connInput conn
  have eventualZero := eventualZero rootData6 thm finitenessFact cone
  have grp := grp cone eventualZero
  have coneBase := coneBase cone eventualZero
  have trivialAction := trivialAction structProps2 (triv structProps2 hStructure10) cone grp (hConeInput2 structProps2 hStructure10 cone eventualZero) coneBase
  have hWeightInput5 := hWeightInput5 structProps2 eventualZero trivialAction
  have hz := hz ratData cone eventualZero coneBase hWeightInput5
  have spanBound2 := spanBound2 finitenessFact cone eventualZero hWeightInput5
  have rk := rk zc dim fact (factDim rootData6 dim) hDimensionAux cone spanBound2
  have pre := pre sectionBound3 cone eventualZero hWeightInput5 (precompBound connInput cone hz spanBound2) (hGroupStep2 sectionBound3 cone grp hWeightInput5 (coneGenerator cone))
  have dimBound3 := dimBound3 zc dim hDimensionAux cone rk
  have galoisTransport3 := galoisTransport3 rootData6 cone (hZeroChar zc dim rankInput char cone rk) dimBound3 (hRationalBound zc dim rootData6 rat cone rk) (hOffdiagInput structProps2 (root rootData6) cone pre dimBound3)
  exact ⟨weaken_existence_conclusion hStructure10, coneInput ratData structProps2 cone eventualZero trivialAction hz, rk, pre, galoisTransport3,
    conv dot_killing_invariant finitenessFact (levelBoundTransfer dot_killing_invariant core) (affineCoordinates4 dot_killing_invariant dom) (baseInput4 dot_killing_invariant dom norm2 hDomainInput) (hCombine12 dot_killing_invariant dom core (hFilterFacts dot_killing_invariant)) galoisTransport3, lieBound dim hSpanBound thm jetComparison,
    symmetryExt connInput jetComparison cone, finalStep4 hSubringInput⟩
end Bound2.V
