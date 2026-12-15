/- Reading edition
Defines finite maps with analytic lifts and fiber norms, then formulates polynomial growth
estimates and conditions ensuring abundant inverse branches returning to a local chart.
-/

import P.AdditionalResults.C.ConeDynamicsAndAnalyticSymmetries
import P.AdditionalResults.A.AnalyticAndPolynomialGrowthPrinciples

set_option autoImplicit false
noncomputable section
namespace ComplexDynamics.Control
open Filter Topology Metric MvPolynomial BoundContext
open Function (Injective Surjective Bijective)
open ComplexConeDynamics.approxClosure (E ConePotentialAndCharts CompatibleGaloisLiftExistence)

def zeroLocus6 {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) := {x | I ≤ defectIdeal ℂ x}
structure FiniteMapWithFiberNorm {ι κ : Type} [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ)) (f : (ι → ℂ) → κ → ℂ)
    (N : ℕ) (w : MvPolynomial κ ℂ) : Prop where
  ne : w ∉ J
  maps : Continuous f ∧ Set.MapsTo f (zeroLocus6 I) (zeroLocus6 J)
  card : ∀ x ∈ zeroLocus6 J, eval x w ≠ 0 → {y ∈ zeroLocus6 I | f y = x}.Finite ∧ {y ∈ zeroLocus6 I | f y = x}.ncard = N
  lift : ∀ n a r (s : E n → κ → ℂ), AnalyticOnBall s a r → (∀ z ∈ ball a r, s z ∈ zeroLocus6 J ∧ eval (s z) w ≠ 0) → ∃ σ : Fin N → E n → ι → ℂ,
    (∀ j, AnalyticOnBall (σ j) a r) ∧ ∀ z ∈ ball a r, Injective (σ · z) ∧ Set.range (σ · z) = {y ∈ zeroLocus6 I | f y = s z}
  norm2 : ∀ P, ∃ Q, (P ∉ I → Q ∉ J) ∧ (∀ y ∈ zeroLocus6 I, eval y P = 0 → eval (f y) Q = 0) ∧
    ∀ x ∈ zeroLocus6 J, eval x w ≠ 0 → eval x Q = ∏ᶠ y ∈ {y ∈ zeroLocus6 I | f y = x}, eval y P
def FiniteMapWithFiberNormExists : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ))
  (f : κ → MvPolynomial ι ℂ), I.IsPrime → IsIntegrallyClosed (MvPolynomial κ ℂ ⧸ J) → (∀ P, P ∈ J ↔ bind₁ f P ∈ I) →
  (∀ i, ∃ χ : Polynomial (MvPolynomial κ ℂ), χ.Monic ∧ χ.eval₂ (bind₁ f).toRingHom (X i) ∈ I) →
    ∃ N w, 0 < N ∧ FiniteMapWithFiberNorm I J (fun y k => eval y (f k)) N w
def HolomorphicCoordinateHeightComparison : Prop := (∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] I J (K : Ideal (MvPolynomial μ ℂ)) (f : (ι → ℂ) → κ → ℂ) g N N' w w',
    K.IsPrime → FiniteMapWithFiberNorm I J f N w → FiniteMapWithFiberNorm J K g N' w' → ∃ w'', FiniteMapWithFiberNorm I K (g ∘ f) (N' * N) w'') ∧
  ∀ (ι : Type) [Fintype ι] n I (f : (ι → ℂ) → E n) N w (s : E n → ι → ℂ) z, FiniteMapWithFiberNorm I ⊥ f N w → eval z w ≠ 0 → ContinuousAt s z →
    (∀ᶠ u in 𝓝 z, s u ∈ zeroLocus6 I ∧ f (s u) = u) → map s (𝓝 z) = 𝓝[zeroLocus6 I] s z
variable (S : Scheme2 ℂ)
abbrev t (x : S.ι → ℂ) : E S.n := x ∘ Sum.inl
structure LinearApproachCondition (N e : ℕ) : Prop where
  le : S.d ≤ N ∧ 0 < e
  F : ∀ i, ∃ w, FiniteMapWithFiberNorm S.I S.I S.map_mem2^[i] (N ^ i) w
  T : ∀ i, ∃ w, FiniteMapWithFiberNorm S.I ⊥ (t S ∘ S.map_mem2^[i]) (e * N ^ i) w
  hLowerBound40 : ∃ C ≥ (1 : ℝ), ∀ i, ∀ y ∈ zeroLocus6 S.I, ‖y‖ ^ S.d ^ i ≤ C ^ S.d ^ i * ‖t S (S.map_mem2^[i] y)‖
def PeriodRepresentationOfChartBounds : Prop := ∀ S : Scheme2 ℂ, ∃ N e, LinearApproachCondition S N e
def ForAllAdmissiblePresentations (P : Scheme2 ℂ → ℕ → Prop) : Prop := ∀ S N e, LinearApproachCondition S N e → P S N
def IsAnalyticInverseBranchFamily (i : ℕ) (a : E S.n) (r : ℝ) {J : Type} (σ : J → E S.n → S.ι → ℂ) : Prop := (∀ j, AnalyticOnBall (σ j) a r) ∧
  ∀ z ∈ ball a r, Injective (σ · z) ∧ ∀ j, σ j z ∈ zeroLocus6 S.I ∧ t S (S.map_mem2^[i] (σ j z)) = z
def IsAnalyticParametrization (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) : Prop := 0 < r ∧ AnalyticOnBall s a r ∧ ∀ z ∈ ball a r, s z ∈ zeroLocus6 S.I ∧ t S (s z) = z
def BranchZeroCountBound : Prop := ForAllAdmissiblePresentations fun S N => ∀ P ∉ S.I, ∃ C : ℝ, ∀ i a (r δ : ℝ) (J : Type) [Fintype J] σ, 0 < δ → δ ≤ r → IsAnalyticInverseBranchFamily S i a r σ →
  (∀ j : J, ∃ z ∈ ball a (r - δ), eval (σ j z) P = 0) → (Fintype.card J : ℝ) ≤ C * (N / S.d) ^ i * (r / δ) ^ (2 * S.n)
def HolomorphicFamilyEstimates : Prop := ForAllAdmissiblePresentations fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, IsAnalyticParametrization S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), 3 * N ^ i ≤ 4 * m ∧ IsAnalyticInverseBranchFamily S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32),
    S.map_mem2^[i] (σ j z) = s z ∧ ‖σ j z - σ j a‖ ≤ ε ∧ ∀ k ≤ i, eval (S.map_mem2^[k] (σ j z)) P ≠ 0
def HasPolynomialGrowth3 (Q : S.R) (D : ℝ) : Prop := 1 ≤ D ∧ ∃ K : ℝ, ∃ w ∉ S.I, ∀ x ∈ zeroLocus6 S.I, eval x w ≠ 0 → ‖eval x Q‖ ≤ K * (1 + ‖x‖) ^ D
def PolynomialBoundFromBaseBall : Prop := ForAllAdmissiblePresentations fun S _ => ∀ (a : E S.n) (ρ R : ℝ), 0 < ρ → ∃ C > (0 : ℝ), ∀ Q D (M : ℝ), HasPolynomialGrowth3 S Q D →
  (∀ y ∈ zeroLocus6 S.I, t S y ∈ ball a ρ → ‖eval y Q‖ ≤ M) → ∀ y₀ ∈ zeroLocus6 S.I, ‖y₀‖ ≤ R → ‖eval y₀ Q‖ ≤ M * Real.exp (C * D)
def LocalPolynomialNormComparison : Prop := ForAllAdmissiblePresentations fun S _ => ∃ Δ ∉ S.I, ∀ x ∈ zeroLocus6 S.I, eval x Δ ≠ 0 → ∀ V ∈ 𝓝[zeroLocus6 S.I] x, ∀ R : ℝ, ∃ C > (0 : ℝ), ∀ Q D, HasPolynomialGrowth3 S Q D →
  ∀ y₀ ∈ zeroLocus6 S.I, ‖y₀‖ ≤ R → ∃ y ∈ V, y ∈ zeroLocus6 S.I ∧ ‖eval y₀ Q‖ ≤ ‖eval y Q‖ * Real.exp (C * D)
def FiberNormGrowthAndLowerBound : Prop := ForAllAdmissiblePresentations fun S N => ∀ w, FiniteMapWithFiberNorm S.I S.I S.map_mem2 N w → ∀ᶠ R : ℝ in atTop, ∃ C > (0 : ℝ), ∀ Q Q' D, HasPolynomialGrowth3 S Q D →
  (∀ x ∈ zeroLocus6 S.I, eval x w ≠ 0 → eval x Q' = ∏ᶠ y ∈ {y ∈ zeroLocus6 S.I | S.map_mem2 y = x}, eval y Q) → HasPolynomialGrowth3 S Q' (D * (N / S.d)) ∧
    ∀ y₀ ∈ zeroLocus6 S.I, ‖y₀‖ ≤ R → ∃ y₁ ∈ zeroLocus6 S.I, ‖y₁‖ ≤ R ∧ (‖eval y₀ Q‖ * Real.exp (-(C * D))) ^ N ≤ ‖eval y₁ Q'‖
def IteratedFiberSublevelCount : Prop := ForAllAdmissiblePresentations fun S N => ∀ᶠ R : ℝ in atTop, ∃ C : ℝ, ∀ P : S.R, ∀ y₀ ∈ zeroLocus6 S.I, ‖y₀‖ ≤ R → ∀ a r s, IsAnalyticParametrization S a r s → ∀ᶠ i in atTop, ∃ z ∈ ball a r,
  {y ∈ zeroLocus6 S.I | S.map_mem2^[i] y = s z}.Finite ∧ (∀ y ∈ zeroLocus6 S.I, S.map_mem2^[i] y = s z → ‖y‖ ≤ R) ∧ ∀ T > (0 : ℝ),
    ({y ∈ zeroLocus6 S.I | S.map_mem2^[i] y = s z ∧ ‖eval y P‖ < ‖eval y₀ P‖ * Real.exp (-(T * (P.totalDegree + 1)))}.ncard : ℝ) * T ≤ C * N ^ i
def NonvanishingLocus (h : S.R) (i : ℕ) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) (g : E S.n → E S.n) : Prop :=
  AnalyticOnBall g a r ∧ ∀ z ∈ ball a r, g z ∈ ball a' (r' / 8) ∧ S.map_mem2^[i] (s' (g z)) = s z ∧ ∀ k ≤ i, eval (S.map_mem2^[k] (s' (g z))) h ≠ 0
def HasManyDistinctBranches (N : ℕ) (h : S.R) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) : Prop :=
  ∀ π > 0, ∃ c : ℕ, ∃ᶠ i in atTop, π ∣ i ∧ ∃ (m : ℕ) (g : Fin m → E S.n → E S.n), N ^ i ≤ c * m ∧ (∀ j, NonvanishingLocus S h i a r s a' r' s' (g j)) ∧
    ∀ z ∈ ball a r, Injective (g · z)
def ExistsReturningBranchChart : Prop := ForAllAdmissiblePresentations fun S N => ∀ h ∉ S.I, ∃ a r s, IsAnalyticParametrization S a r s ∧ (∀ z ∈ ball a r, s z ≠ 0 ∧ map s (𝓝 z) = 𝓝[zeroLocus6 S.I] s z) ∧ HasManyDistinctBranches S N h a r s a r s
def AnalyticContractionAndFixedPoint : Prop := ∀ n (a : E n) (r : ℝ) (g : E n → E n), 0 < r → AnalyticOnBall g a r → Set.MapsTo g (ball a r) (ball a (r / 8)) →
  (∀ z ∈ ball a (r / 4), ‖fderiv ℂ g z‖ ≤ 1 / 2 ∧ ∀ z' ∈ ball a (r / 4), ‖g z - g z'‖ ≤ ‖z - z'‖ / 2) ∧ ∃ p ∈ ball a (r / 8), g p = p
def AnalyticUniquenessOnBranchOrbit : Prop := ForAllAdmissiblePresentations fun S N => ∀ h a r s π g₀ p, IsAnalyticParametrization S a r s → HasManyDistinctBranches S N h a r s a r s → 0 < π → NonvanishingLocus S h π a r s a r s g₀ → p ∈ ball a r → g₀ p = p →
  ∀ q : E S.n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, (∃ i g, NonvanishingLocus S h (π * i) a r s a r s g ∧ g p = x) → q x = 0) → q =ᶠ[𝓝 p] 0
def uniformFromCore : Prop := PeriodRepresentationOfChartBounds → ExistsReturningBranchChart → AnalyticContractionAndFixedPoint → AttractingFixedPointLinearization → AnalyticUniquenessOnBranchOrbit → CompatibleGaloisLiftExistence

end ComplexDynamics.Control
