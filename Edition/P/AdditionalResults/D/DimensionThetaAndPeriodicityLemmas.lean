/- Reading edition
States dimension theory for complex varieties and entire maps, growth and closure
properties of theta-type functions, lattice and integer relation lemmas, and periodic
prime and preperiodic point results for homogeneous polynomial maps.
-/

import P.AdditionalResults.D.DenseSmallAndPreperiodicPoints
import P.AdditionalResults.V.VolumeFiberMeasureAndInterpolationLemmas
import P.AdditionalResults.A.AdmissibleWeightsAndEquilibriumMeasures

set_option autoImplicit false
noncomputable section
namespace Bound2.V
open MvPolynomial Filter Topology Classical Coordinates4 Bound2.A Metric
open Function (Injective)
open Module (finrank)

def polynomialZeroLocus {ι : Type} (T : Set (ι → ℂ)) : Set (ι → ℂ) := {x | ∀ P : Place2 ι, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def IndependentCoordsOn {ι : Type} {n : ℕ} (Z : Set (ι → ℂ)) (c : Fin n → ι) : Prop := ∀ A : Place2 (Fin n), (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0
def AlgebraicDimensionProperties : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ n (c : Fin n → ι), IndependentCoordsOn Z c → n ≤ dim Z) ∧ (Z.Nonempty → ∃ c : Fin (dim Z) → ι, IndependentCoordsOn Z c) ∧
  (∀ Z', Z' ⊆ polynomialZeroLocus Z → dim Z' ≤ dim Z) ∧ (∀ p : Ideal (Place2 ι), p.IsPrime → (∀ P, P ∈ p ↔ ∀ x ∈ Z, eval x P = 0) → CoordIndex p (dim Z)) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), (∀ P : Place2 ι, aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0) → BoundContext.translateWitt ℂ (Set.range y) = dim Z
def ConeDimensionTrdeg : Prop := ∀ (ι Ω : Type) [Fintype ι] [Field Ω] [Algebra ℂ Ω] (Z : Set (ι → ℂ)) (y : ι → Ω), y ≠ 0 → (∀ x ∈ Z, ∀ c : ℂ, c ≠ 0 → c • x ∈ Z) →
  (∀ e (P : Place2 ι), P.IsHomogeneous e → (aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0)) → BoundContext.translateWitt ℂ (BoundContext.embed2 y) + 1 = dim Z
def ForAllAdmissibleData5 (P : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], P E
def EntireMapAnalyticityAndUniqueness : Prop := ForAllAdmissibleData5 fun E _ _ _ => (ForAllAdmissibleData5 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → AnalyticOnNhd ℂ f Set.univ) ∧ ∀ f : E → ℂ, Differentiable ℂ f →
  (f ≠ 0 → Dense {x | f x ≠ 0}) ∧ ∀ (M : AddSubgroup E) x, (∀ v ∈ M, ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ • v ∈ M) → (∀ v ∈ M, f (x + v) = 0) →
    ∀ v ∈ Submodule.span ℂ (M : Set E), f (x + v) = 0
def growthRate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : ℕ :=
  finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap)
def LocalAnalyticFactorizationByRank : Prop := ForAllAdmissibleData5 fun E _ _ _ => ForAllAdmissibleData5 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → ∃ (p : E) (π : F →L[ℂ] Fin (growthRate f p) → ℂ) (h : (Fin (growthRate f p) → ℂ) → F),
  AnalyticAt ℂ h (π (f p)) ∧ (∀ᶠ x in 𝓝 p, f x = h (π (f x))) ∧ ((∀ᶠ x in 𝓝 p, f x = f p → x = p) → Injective (fderiv ℂ f p))
def DerivativeRankLeImageDimension : Prop := ForAllAdmissibleData5 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (f : E → ι → ℂ), Differentiable ℂ f → ∀ p, growthRate f p ≤ dim (Set.range f)
def IsAlgebraicOverCoordinates {X ι : Type} (f : X → ι → ℂ) (g : X → ℂ) : Prop := ∃ Q : Polynomial (Place2 ι), (∀ x, Q.eval₂ (eval (f x)) (g x) = 0) ∧ ∃ x, Q.map (eval (f x)) ≠ 0
def EntireMapDimensionFacts : Prop := ForAllAdmissibleData5 fun E _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : E → ι → ℂ) (w : E → κ → ℂ), Differentiable ℂ f → Differentiable ℂ w →
  (∃ p : Ideal (Place2 ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ x, eval (f x) P = 0) ∧ ((∀ k, IsAlgebraicOverCoordinates f (w · k)) → dim (Set.range w) ≤ dim (Set.range f)) ∧
  dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) + Fintype.card κ ∧
  (dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) → ∀ k, IsAlgebraicOverCoordinates f (w · k)) ∧
  ∀ k, IsAlgebraicOverCoordinates f (w · k) → (∃ x, w x k ≠ 0) → ∃ P : Place2 ι, (∃ x, eval (f x) P ≠ 0) ∧ ∀ x, w x k = 0 → eval (f x) P = 0
def GenericOpennessOfAnalyticImmersions : Prop := ForAllAdmissibleData5 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (p : Ideal (Place2 ι)), CoordIndex p (finrank ℂ E) → ∃ w ∉ p, ∀ (γ : E → ι → ℂ) z, AnalyticAt ℂ γ z →
  (∀ᶠ u in 𝓝 z, γ u ∈ zeroLocus6 p) → Injective (fderiv ℂ γ z) → eval (γ z) w ≠ 0 → map γ (𝓝 z) = 𝓝[zeroLocus6 p] γ z

abbrev RealBasis (g : ℕ) := Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
abbrev basisLattice {g : ℕ} (b : RealBasis g) : Submodule ℤ (Fin g → ℂ) := .span ℤ (Set.range b)
section ExpansionSection
variable {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι] (b : RealBasis g) (χ : ι → τ → ℤ) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ)
def IsAffinePeriod (l : Fin g → ℂ) (a : (Fin g → ℂ) →ᵃ[ℂ] τ → ℂ) : Prop := ∀ z u, Ψ (z + l, u + a z) = Ψ (z, u)
structure IsEquivariantPeriodicMap : Prop where
  hDifferentiable6 : Differentiable ℂ Ψ
  hShift24 : ∀ z u s i, Ψ (z, u + s) i = Complex.exp (∑ j, χ i j * s j) * Ψ (z, u) i
  hExists27 : ∀ l ∈ basisLattice b, ∃ a, IsAffinePeriod Ψ l a
def Control (x : ι → ℂ) : Prop := ∀ z (w : τ → ℝ), (∀ i, Ψ (z, 0) i ≠ 0 → ∑ j, χ i j * w j ≤ 0) → (∀ i, x i ≠ 0 → 0 ≤ ∑ j, χ i j * w j) → w = 0
end ExpansionSection
def ForBoundedPolynomialFamilies (P : ∀ {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι], RealBasis g → (ι → τ → ℤ) → ((Fin g → ℂ) × (τ → ℂ) → ι → ℂ) → Prop) : Prop :=
  ∀ g (τ ι : Type) [Fintype τ] [Fintype ι] (b : RealBasis g) (χ : ι → τ → ℤ) Ψ, IsEquivariantPeriodicMap b χ Ψ → P b χ Ψ
def AffinePeriodsExtendToLattice : Prop := ∀ g (τ ι : Type) (b : RealBasis g) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ), (∀ l, ∃ a, IsAffinePeriod Ψ (b l) a) → ∀ l ∈ basisLattice b, ∃ a, IsAffinePeriod Ψ l a
def PolynomialBallGrowthBound : Prop := ForBoundedPolynomialFamilies fun {_ _ ι _ _} _ _ Ψ => ∀ p, ∃ R > (0 : ℝ), ∃ C : ℕ, ∀ (P : Place2 ι) (M : ℝ), (∀ x ∈ closedBall p R, ‖eval (Ψ x) P‖ ≤ M) →
  ∀ x ∈ ball p (3 * R), ‖eval (Ψ x) P‖ ≤ 2 ^ (C * P.totalDegree) * M
def ImageDimensionLeSomeDerivativeRank : Prop := ForBoundedPolynomialFamilies fun _ _ Ψ => ∃ p, dim (Set.range Ψ) ≤ growthRate Ψ p
def RankBoundsDimDerivation : Prop := AlgebraicDimensionProperties → EntireMapAnalyticityAndUniqueness → LocalAnalyticFactorizationByRank → PolynomialBallGrowthBound → ImageDimensionLeSomeDerivativeRank
def ImmersionWitnessCoordinate : Prop := ForBoundedPolynomialFamilies fun {_ τ _ _ _} b χ Ψ => ∀ p₀, Injective (fderiv ℂ Ψ p₀) → ∃ (J : _ → Unit → ℂ) (m : Unit → τ → ℤ),
  IsEquivariantPeriodicMap b (Sum.elim χ m) (fun p => Sum.elim (Ψ p) (J p)) ∧ J p₀ () ≠ 0 ∧ ∀ p, J p () ≠ 0 → Injective (fderiv ℂ Ψ p)
def LocalCompactnessModuloPeriods : Prop := ForBoundedPolynomialFamilies fun b χ Ψ => ∀ x, Control χ Ψ x → (x ∈ closure (Set.range Ψ) → x ∈ Set.range Ψ) ∧ ∃ K, IsCompact K ∧ ∀ᶠ x' in 𝓝 x, ∀ z u, Ψ (z, u) = x' →
  ∃ l ∈ basisLattice b, ∃ a, IsAffinePeriod Ψ l a ∧ (z + l, u + a z) ∈ K
def ZariskiClosureWithinClosure : Prop := ForBoundedPolynomialFamilies fun {g τ _ _ _} _ χ Ψ => dim (Set.range Ψ) = g + Fintype.card τ → (∃ x ∈ polynomialZeroLocus (Set.range Ψ), Control χ Ψ x) → polynomialZeroLocus (Set.range Ψ) ⊆ closure (Set.range Ψ)
def ClosureInclusionDerivation : Prop := AlgebraicDimensionProperties → EntireMapAnalyticityAndUniqueness → EntireMapDimensionFacts → GenericOpennessOfAnalyticImmersions → ImageDimensionLeSomeDerivativeRank → ImmersionWitnessCoordinate → LocalCompactnessModuloPeriods → Z.DensePreconnectedPrincipalOpen → ZariskiClosureWithinClosure
def LatticeEndomorphismFiniteIndex : Prop := ∀ g (b : RealBasis g) (ψ : (Fin g → ℂ) →ₗ[ℝ] Fin g → ℂ), Injective ψ → (∀ l ∈ basisLattice b, ψ l ∈ basisLattice b) → ∃ N : ℕ, 0 < N ∧ ∀ z, ψ z ∈ basisLattice b → N • z ∈ basisLattice b
def IntegerAnnihilatorBasis : Prop := ∀ t (L : Submodule ℂ (Fin t → ℂ)), ∃ (r N : ℕ) (n m : Fin r → Fin t → ℤ), 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ k, ∀ s ∈ L, ∑ j, n k j * s j = 0) ∧ ∀ s : Fin t → ℂ, (∀ k, ∑ j, n k j * s j = 0) → ∀ n' : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n' j * s' j = 0) → ∑ j, n' j * s j = 0
def ExponentialOrbitClosureByRelations : Prop := ∀ t (ι : Type) [Fintype ι] (χ : ι → Fin t → ℤ) (x : ι → ℂ) (L : Submodule ℂ (Fin t → ℂ)) (s : Fin t → ℂ),
  (∀ n : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n j * s' j = 0) → ∑ j, n j * s j = 0) → let e := fun (s : Fin t → ℂ) i => Complex.exp (∑ j, χ i j * s j) * x i; e s ∈ polynomialZeroLocus (e '' L)

def HomogeneousMapIntegralLocal : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → Place2 ι), 0 < d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) →
  (bind₁ F : Place2 ι →ₐ[ℂ] Place2 ι).toRingHom.IsIntegral ∧ ∀ x ≠ 0, ∀ᶠ x' in 𝓝 x, (∃ c : ℂ, ev F x' = c • ev F x) → ∃ c : ℂ, x' = c • x
def PrimeIdealOfWeightScaling : Prop := ∀ (ι κ : Type) [Fintype κ] (w : ι → κ) (Q : Ideal (Place2 ι)), Q.IsPrime → ∃ Q' : Ideal (Place2 ι), Q'.IsPrime ∧
  ∀ P, P ∈ Q' ↔ ∀ c : κ → ℂ, (∀ k, c k ≠ 0) → bind₁ (fun i => C (c (w i)) * X i) P ∈ Q
def HasGoingDown2 {R : Type} [CommRing R] (φ : R →+* R) : Prop := ∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → Q ≤ P.comap φ → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap φ = Q
def IntegralExtensionWithGoingDown : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R), φ.toRingHom.IsIntegral →
  ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℂ R') (i : R →ₐ[ℂ] R') (φ' : R' →+* R'), Algebra.FiniteType ℂ R' ∧ Injective i ∧ i.toRingHom.IsIntegral ∧
    (∀ x, φ' (i x) = i (φ x)) ∧ HasGoingDown2 φ'
def IsPreperiodic {X : Type} (f : X → X) (x : X) : Prop := ∃ a b, a < b ∧ f^[b] x = f^[a] x
def PreperiodicMinimalPrimesOfMappedIdeal : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsNoetherianRing R] (j : A →+* R) (ψ : A →+* A) (φ : R →+* R) (m : Ideal A) (P : Ideal R),
  ψ.IsIntegral → (∀ x, φ (j x) = j (ψ x)) → HasGoingDown2 φ → m.IsMaximal → IsPreperiodic (Ideal.comap ψ) m → P ∈ (m.map j).minimalPrimes → IsPreperiodic (Ideal.comap φ) P
def PeriodicPrimeAvoidance : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : Place2 κ →ₐ[ℂ] R) (θ : κ → Place2 κ)
  (Q : Ideal R), φ.toRingHom.IsIntegral → (bind₁ θ : Place2 κ →ₐ[ℂ] Place2 κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → Q ∈ ((Q.comap j).map j).minimalPrimes →
  (∃ᶠ s in gen (Q.comap j), IsPreperiodic (ev θ) s) → ∀ a ∉ Q, ∃ P : Ideal R, P.IsPrime ∧ Q ≤ P ∧ a ∉ P ∧ IsPreperiodic (Ideal.comap φ) P
def PeriodicPrimeDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → IntegralExtensionWithGoingDown → PreperiodicMinimalPrimesOfMappedIdeal → PeriodicPrimeAvoidance
def InvariantPrimePeriodicDense : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → Place2 ι) (p : Ideal (Place2 ι)), 2 ≤ d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) → p.IsPrime →
  (∀ x ∈ zeroLocus6 p, ∀ c : ℂ, c • x ∈ zeroLocus6 p) → p.comap (bind₁ F) = p → ∃ᶠ x in gen p, ∃ π > 0, ∃ c : ℂ, (ev F)^[π] x = c • x
def PeriodicSubvarietyPreperiodicPoint : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) (p : Ideal (Place2 (Fin (N + 1)))), 2 ≤ d → p.IsPrime → IsPreperiodic (Ideal.comap (bind₁ f.F)) p → ∀ A ∉ p,
  ∃ x ∈ f.preperiodicPoints, eval x A ≠ 0 ∧ x ∈ polynomialZeroLocus {y | ∃ c : ℂ, c ≠ 0 ∧ c • y ∈ zeroLocus6 p}
def PreperiodicPointDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → PrimeIdealOfWeightScaling → InvariantPrimePeriodicDense → PeriodicSubvarietyPreperiodicPoint
def MaximalSubvarietyIdealCriterion : Prop := ∀ N M (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)) S, BiProjectiveVariety Γ → IsConeVariety S → Maximal (fun Z' => BiProjectiveVariety Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z →
  ∀ Q : Ideal (Place2 _), Q.IsPrime → (∀ P, (∀ x ∈ Γ, eval x P = 0) → P ∈ Q) → (∀ P, (∀ x ∈ S, eval x P = 0) → rename Sum.inr P ∈ Q) → (∀ P ∈ Q, ∀ x ∈ Z, eval x P = 0) →
    ∀ P, (∀ x ∈ Z, eval x P = 0) → P ∈ Q
def PreperiodicDensityTransfer : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y, 2 ≤ d → IsConeVariety Y → (IsDenseIn f.preperiodicPoints Y → IsDenseIn {x | IsPreperiodic f.map_mem2 x} Y) ∧
  ∀ n, IsDenseIn f.preperiodicPoints (polynomialZeroLocus (f.map_mem2^[n] '' Y)) → IsDenseIn f.preperiodicPoints Y
def PerturbationWithPrimeHeightBound : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] (L : Submodule ℂ R) n (G : Fin n → R), ∃ h : Fin n → R, (∀ i, h i ∈ L) ∧
  ∀ P : Ideal R, P.IsPrime → (∀ i, G i + h i ∈ P) → (∃ x ∈ L, x ∉ P) → n ≤ P.height
def IterateRepresentationDerivation : Prop := PerturbationWithPrimeHeightBound → IterateEndomorphismRepresentation
end Bound2.V
