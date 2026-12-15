/- Reading edition
Defines integrality, height and spanning predicates for graded algebras with derivations,
and states propositions on denominators of normalized iterated derivatives, auxiliary
function construction and low-degree vanishing polynomials.
-/

import P.PureShimura.M.ModularFormUniformityStatements
import P.PureShimura.E.EffectiveArithmeticInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Auxiliary56
open MvPolynomial
open W (IsBoundedAlgebraic)

abbrev AlgebraicIntegers : Subring ℂ := (integralClosure ℤ ℂ).toSubring
abbrev algebraicSubring : Subring ℂ := Siegel2.F.AlgNumbers.toSubring
section
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R) (δ : σ → Derivation ℂ R R)
  (𝔇 : MvPolynomial σ ℂ) (d : ℕ)
def matrix_point_norm_two_sided (K : Subring ℂ) : MvPolynomial σ K →+* R := eval₂Hom ((algebraMap ℂ R).comp K.subtype) x
def PortIndex (K : Subring ℂ) (r : R) : Prop := (matrix_point_norm_two_sided x K).IsIntegralElem r
def iteratedDerivation3 : List σ → R →ₗ[ℂ] R
  | [] => .id
  | i :: l => (δ i).toLinearMap ∘ₗ iteratedDerivation3 l - ((l.length : R) * aeval x (pderiv i 𝔇)) • iteratedDerivation3 l
structure GradedDerivationSystem : Prop where
  dom : IsDomain R ∧ ∀ r, PortIndex x ⊤ r
  inducedMap : 1 ∈ V 0 ∧ (∀ i, x i ∈ V 1) ∧ ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k)
  ind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0
  shiftDerivation : ∀ i, (∀ k, ∀ r ∈ V k, δ i r ∈ V (k + d)) ∧ δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0
  hInvol : 𝔇.IsHomogeneous (d + 1) ∧ aeval x 𝔇 ≠ 0 ∧ ∀ μ, 𝔇.coeff μ ∈ AlgebraicIntegers
def TaggedMatrixRank (T : Set R) (n : ℕ) : Prop := ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ T) →
  ∃ P : Fin (n + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0
def HasFiniteRankData (Δ ν : ℕ) : Prop := TaggedMatrixRank x Set.univ ν ∧ ∃ R₀ : Subalgebra ℂ R, (∀ i, x i ∈ R₀) ∧ TaggedMatrixRank x R₀ Δ ∧ ∀ k, ∀ r ∈ V k,
  ∃ m : Multiset R, r ∈ m ∧ ∀ j, (m.map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ R₀
variable [Fintype σ]
def HasHeightBound2 (B : ℝ) (k : ℕ) (r : R) : Prop := ∀ (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ), (∀ c, χ (algebraMap ℂ R c) = τ c) →
  ‖χ r‖ ≤ Real.exp B * ‖χ ∘ x‖ ^ k
variable [DecidableEq σ]
def multinomialDenom (l : List σ) : ℕ := ∏ i, (l.count i).factorial
def normalizedDerivative2 (n : ℕ) (l : List σ) (r : R) : R := ((n : ℂ) ^ (2 * l.length) / multinomialDenom l) • iteratedDerivation3 x δ 𝔇 l r
def IsGoodAuxiliary (n : ℕ) (P B : ℝ) (k : ℕ) (F : R) : Prop := F ∈ V k ∧ ∀ l, PortIndex x AlgebraicIntegers (normalizedDerivative2 x δ 𝔇 n l F) ∧
  HasHeightBound2 x (B + l.length * P) (k + l.length * d) (normalizedDerivative2 x δ 𝔇 n l F)
variable {m : ℕ} (φ : Fin m → R) (κ : Fin m → ℕ)
def monomialSpan5 (k : ℕ) : Set R := {g | ∃ (a : Fin m) (μ : σ →₀ ℕ), μ.degree + κ a = k ∧ g = aeval x (monomial μ (1 : ℂ)) * φ a}
def BoundedRepresentation (K : Set ℂ) (k : ℕ) (r : R) : Prop := r ∈ AddSubmonoid.closure {u | ∃ c ∈ K, ∃ g ∈ monomialSpan5 x φ κ k, u = c • g}
structure IsVanishingOrderSystem {A : Type} (ev : A → ℂ → R →ₐ[ℂ] ℂ) (O : A → ℕ → Ideal R) : Prop where
  hom : ∀ y t k, ∀ r ∈ V k, ev y t r = t ^ k * ev y 1 r
  ord : ∀ y, O y 0 = ⊤ ∧ ∀ j, ∀ r ∈ O y (j + 1), r ∈ O y j ∧ ev y 1 r = 0
  shiftDerivation : ∀ y j k, ∀ r ∈ V k, (r ∈ O y (j + 1) → ∀ i, δ i r ∈ O y j) ∧
    (ev y 1 (aeval x 𝔇) ≠ 0 → ev y 1 r = 0 → (∀ i, δ i r ∈ O y j) → r ∈ O y (j + 1))
structure ApproximationSetup (n : ℕ) (P C : ℝ) (K : IntermediateField ℚ ℂ) : Prop where
  pos : 0 < n ∧ FiniteDimensional ℚ K ∧ ∀ a, PortIndex x AlgebraicIntegers (φ a)
  gen : ∀ k, (∀ r ∈ V k, PortIndex x algebraicSubring r → BoundedRepresentation x φ κ Set.univ k r) ∧ ∀ g ∈ monomialSpan5 x φ κ k, IsGoodAuxiliary V x δ 𝔇 d n P (C + k * P) k g ∧
    ∀ l, BoundedRepresentation x φ κ K (k + l.length * d) (iteratedDerivation3 x δ 𝔇 l g)
end
def UniformGradedProperty (P : ∀ (_ e : ℕ) {R : Type} [CommRing R] [Algebra ℂ R], (ℕ → Submodule ℂ R) → (Fin (e + 1) → R) →
    (Fin (e + 1) → Derivation ℂ R R) → MvPolynomial (Fin (e + 1)) ℂ → ℕ → Prop) : Prop :=
  ∀ e, ∃ c, ∀ (R : Type) [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) x δ 𝔇 d, GradedDerivationSystem V x δ 𝔇 d → P c e V x δ 𝔇 d

def NumberFieldBounds3 : Prop := UniformGradedProperty fun _ _ R _ _ V x δ 𝔇 d => AlgebraicIndependent ℂ x ∧ (∀ l l', l.Perm l' → iteratedDerivation3 x δ 𝔇 l = iteratedDerivation3 x δ 𝔇 l') ∧
  (∀ k l, ∀ r ∈ V k, iteratedDerivation3 x δ 𝔇 l r ∈ V (k + l.length * d)) ∧ ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O, IsVanishingOrderSystem V x δ 𝔇 ev O →
    ∀ y k j, ∀ r ∈ V k, (∀ l, r ∈ O y (j + l.length) → iteratedDerivation3 x δ 𝔇 l r ∈ O y j) ∧
      (ev y 1 (aeval x 𝔇) ≠ 0 → (∀ l, l.length < j → ev y 1 (iteratedDerivation3 x δ 𝔇 l r) = 0) → r ∈ O y j)
def archimedeanSizeBoundInputs : Prop := UniformGradedProperty fun _ _ R _ _ V x _ _ _ => (∀ B k r, PortIndex x AlgebraicIntegers r → HasHeightBound2 x B k r → ∀ (A : Type) (X : Set A) a b,
    (∀ y ∈ X, ∃ χ : R →ₐ[ℂ] ℂ, χ r = a y ∧ χ ∘ x = b y) → W.IntegralBoundedRelation X B k a b) ∧ ∀ k, ∀ r ∈ V k, PortIndex x algebraicSubring r → ∃ C, HasHeightBound2 x C k r
def ThetaTorsionAndClosedSubgroupBounds : Prop := UniformGradedProperty fun _ _ R _ _ V x δ _ _ => ∀ ν, TaggedMatrixRank x Set.univ ν → (∀ i r, PortIndex x algebraicSubring r → PortIndex x algebraicSubring (δ i r)) ∧
  ∃ (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), (∀ a, φ a ∈ V (κ a) ∧ PortIndex x AlgebraicIntegers (φ a)) ∧ ∀ k, ∀ r ∈ V k, PortIndex x algebraicSubring r → BoundedRepresentation x φ κ algebraicSubring k r
def transcendentalRatioDiscVariation : Prop := UniformGradedProperty fun c _ R _ _ _ x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ (Y C₀ : ℝ), (∀ a, HasHeightBound2 x C₀ (κ a) (φ a) ∧
    ∀ i, BoundedRepresentation x φ κ algebraicSubring (κ a + d) (δ i (φ a))) → (∀ μ, IsBoundedAlgebraic Y (𝔇.coeff μ)) → (d + 2 : ℝ) ≤ Y →
  ∃ (C : ℝ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K ∧ ∀ k, ∀ g ∈ monomialSpan5 x φ κ k, ∀ l,
    BoundedRepresentation x φ κ K (k + l.length * d) (iteratedDerivation3 x δ 𝔇 l g) ∧ HasHeightBound2 x (C + (k + l.length) * Y ^ c) (k + l.length * d) (normalizedDerivative2 x δ 𝔇 1 l g)
def hasseDerivationDenominatorBound : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (A : ValuationSubring F) (π : A) (T : ℕ → E →+ E), ¬ IsUnit π → (∀ a : A, a ≠ 0 → ∃ k, a ∣ π ^ k) → π ≠ 0 →
  T 0 = AddMonoidHom.id E → (∀ m f g, T m (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, T p.1 f * T p.2 g) →
  (∀ m (a : A), IsIntegral A (T m (algebraMap F E a))) → ∀ m f, IsIntegral A f →
    IsIntegral A ((Module.finrank F E * algebraMap F E π ^ 3) ^ (2 * m) * T m f)
def IntegralityDescent : Prop := ∀ (σ F E : Type) [Fintype σ] [DecidableEq σ] [Field F] [Field E] [Algebra (MvPolynomial σ algebraicSubring) F]
  [IsFractionRing (MvPolynomial σ algebraicSubring) F] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (j : MvPolynomial σ algebraicSubring →+* E)
  (i₀ : AlgebraicIntegers →+* algebraicSubring) (D : σ → Derivation ℤ E E), (∀ p, j p = algebraMap F E (algebraMap _ F p)) → (∀ a, (i₀ a : ℂ) = a) →
  (∀ i p, D i (j p) = j (pderiv i p)) → ∀ (f y : E) (l : List σ) p, (j.comp (map i₀)).IsIntegralElem f →
  multinomialDenom l * y = j (map i₀ p) * Module.finrank F E ^ (2 * l.length) * l.foldr (D ·) f → j.IsIntegralElem y →
    (j.comp (map i₀)).IsIntegralElem y
def derivationDenominatorImplication : Prop := hasseDerivationDenominatorBound → IntegralityDescent
def normalizedDerivativeIntegrality : Prop := UniformGradedProperty fun _ _ R _ _ V x δ 𝔇 _ => ∀ Δ ν (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), HasFiniteRankData V x Δ ν →
  (∀ a, φ a ∈ V (κ a) ∧ PortIndex x AlgebraicIntegers (φ a)) → ∃ n, 0 < n ∧ n ≤ ν ^ Δ ∧ ∀ k, ∀ g ∈ monomialSpan5 x φ κ k, ∀ l, PortIndex x AlgebraicIntegers (normalizedDerivative2 x δ 𝔇 n l g)
def denominatorIntegralityImplication : Prop := NumberFieldBounds3 → ThetaTorsionAndClosedSubgroupBounds → IntegralityDescent → normalizedDerivativeIntegrality
def polynomialActionDataExists : Prop := UniformGradedProperty fun c _ R _ _ V x δ 𝔇 d => ∀ (Δ ν : ℕ) (Y : ℝ), HasFiniteRankData V x Δ ν → (∀ μ, IsBoundedAlgebraic Y (𝔇.coeff μ)) →
  d + 2 + Δ + Real.log ν ≤ Y → ∃ (m : ℕ) (φ : Fin m → R), ∃ κ n C K, ApproximationSetup V x δ 𝔇 d φ κ n (Y ^ c) C K
def polynomialActionImplication : Prop := archimedeanSizeBoundInputs → ThetaTorsionAndClosedSubgroupBounds → transcendentalRatioDiscVariation → normalizedDerivativeIntegrality → polynomialActionDataExists
def MultiplicityEstimate : Prop := UniformGradedProperty fun _ _ R _ _ V x δ 𝔇 d => ∀ (𝔭 : Ideal R) (J : Finset _) (h : ℕ → ℕ), Monotone h →
  (∀ k, ∀ g ∈ V k, g ∈ 𝔭 → (∀ i ∈ J, δ i g ∈ 𝔭) → ∀ i, δ i g ∈ 𝔭) →
  (∀ k (f : Fin (h k + 1) → R), (∀ i, f i ∈ V k) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∑ i, a i • f i ∈ 𝔭) → ∀ k j,
    ∃ Λ : R →ₗ[ℂ] Fin (j ^ J.card * h (k + j * d)) → ℂ, ∀ r ∈ V k, Λ r = 0 → ∀ l, l.length < j → iteratedDerivation3 x δ 𝔇 l r ∈ 𝔭
def IntegralBasisChangeBound : Prop := UniformGradedProperty fun _ _ R _ _ V x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ n P C K (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O
  (Ξ : Finset A) (η : ℝ) (N : ℕ), ApproximationSetup V x δ 𝔇 d φ κ n P C K → IsVanishingOrderSystem V x δ 𝔇 ev O → 0 ≤ P → 0 ≤ η →
  (∀ b ∈ Ξ, ev b 1 (aeval x 𝔇) ≠ 0 ∧ W.HasBoundedRepresentative η (ev b 1 ∘ x)) → ∃ C' : ℝ, ∀ (k j q ρ : ℕ) (Λ : R →ₗ[ℂ] Fin ρ → ℂ)
    (E : Fin N → Submodule ℂ R), 0 < q → V k ≤ Submodule.span ℂ {r ∈ V k | PortIndex x algebraicSubring r} →
    (∀ r ∈ V k, Λ r = 0 → ∀ b ∈ Ξ, r ∈ O b j) → (∀ t, ∃ f : Fin ((q + 1) * ρ + 1) → R, (∀ i, f i ∈ V k) ∧
      ∀ a : _ → ℂ, ∑ i, a i • f i ∈ E t → a = 0) →
    ∃ F, IsGoodAuxiliary V x δ 𝔇 d n P (C' + k * (P + 1) + (k + j) * (P + (d + 1) * η) / q) k F ∧ (∀ b ∈ Ξ, F ∈ O b j) ∧ ∀ t, F ∉ E t
def auxiliaryConstructionImplication : Prop := E.ArithmeticActionClosedSetCriterion → NumberFieldBounds3 → IntegralBasisChangeBound
def ZeroEstimateExtension : Prop := UniformGradedProperty fun _ _ R _ _ V x δ 𝔇 d => ∀ N, ∃ C : ℝ, ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) n P B k F j,
  IsVanishingOrderSystem V x δ 𝔇 ev O → T.card ≤ N → 0 < n → 0 ≤ P → IsGoodAuxiliary V x δ 𝔇 d n P B k F → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∉ O b j) →
  ∃ G ∈ V (k + j * d), PortIndex x AlgebraicIntegers G ∧ HasHeightBound2 x (C + B + j * P) (k + j * d) G ∧ (∀ b ∈ T, ev b 1 G ≠ 0) ∧
    ∀ y i, F ∈ O y (i + j) → G ∈ O y i
def lowDegreeVanishingPolynomial : Prop := ∀ (σ : Type) [Fintype σ] (S : Finset (σ → ℂ)) (Φ : MvPolynomial σ ℂ) (m r : ℕ), Φ ≠ 0 →
  (∀ a ∈ S, Φ ∈ RingHom.ker (eval a) ^ m) → Fintype.card σ * Φ.totalDegree < (r + 1) * m →
  ∃ Ψ : MvPolynomial σ ℂ, Ψ ≠ 0 ∧ Ψ.totalDegree ≤ r ∧ ∀ a ∈ S, eval a Ψ = 0
def homogeneousVanishingPolynomialExists : Prop := UniformGradedProperty fun _ e R _ _ V x δ 𝔇 _ => ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) ν k, ∀ F ∈ V k,
  IsVanishingOrderSystem V x δ 𝔇 ev O → TaggedMatrixRank x Set.univ ν → 0 < k → F ≠ 0 → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∈ O b k) →
  ∃ j ≤ (e + 1) * ν, ∃ Ψ : MvPolynomial _ ℂ, Ψ ≠ 0 ∧ Ψ.IsHomogeneous j ∧ ∀ b ∈ T, ev b 1 (aeval x Ψ) = 0
def homogeneousVanishingImplication : Prop := NumberFieldBounds3 → lowDegreeVanishingPolynomial → homogeneousVanishingPolynomialExists

end PureShimura2.Auxiliary56
