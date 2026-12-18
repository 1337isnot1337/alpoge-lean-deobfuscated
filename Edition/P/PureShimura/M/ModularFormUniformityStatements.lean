/- Reading edition
Defines propositions about uniform bounds for weighted norms of automorphic functions on
period domains, including Lipschitz control, decay away from cusps and polynomially
bounded spanning families.
-/

import P.PureShimura.A.ArithmeticHeightAndEmbeddingDefinitions
import P.PureShimura.A.AutomorphicFormGrowthInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.W
open Matrix Complex Filter Topology
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
variable (D : Datum2)

def FrameworkConditions : Set (SquareMatrix D.n ℝ) := connectedComponentIn {g | hasFamilySizeWithAdvice D g} 1
def norm2 (k : ℕ) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : ℝ := ‖f y‖ * √(blockMinGram D y ^ k)
def approxClosure (r : ℝ) (x y : Vec2 D.n ℝ) : Prop := x ∈ D.X ∧ (x - y) ⬝ᵥ D.twistedKillingForm y *ᵥ (x - y) ≤ r ^ 2
def IsTrivialOn (t : SquareMatrix D.n ℝ) : Set (Vec2 D.n ℝ) := {y ∈ D.X | t *ᵥ y = y}
def FormAlgebra (r : ℝ) (h t t' : SquareMatrix D.n ℝ) : Prop := ∃ u ∈ FrameworkConditions D, (∀ i j, |(u - 1) i j| ≤ r) ∧ t' * (h * u) = h * u * t
structure IsCoveringData (t : Fin 2 → SquareMatrix D.n ℝ) (Ω : Set (Vec2 D.n ℝ)) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (l : ι → SquareMatrix D.n ℝ)
    (K : ι → ι → Set (Vec2 D.n ℝ)) : Prop where
  cls : ∀ a, ∀ y ∈ IsTrivialOn D (l a), ∃ h ∈ FrameworkConditions D, h *ᵥ D.y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ FrameworkConditions D, h *ᵥ D.y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ FormAlgebra D r h (t i) (l a)
  rational_point_approximation_holds : ∀ h ∈ FrameworkConditions D, h *ᵥ D.y₀ ∈ Ω → ∀ a b, s a = 0 → s b = 1 → FormAlgebra D η h (t 0) (l a) → FormAlgebra D η h (t 1) (l b) →
    ∀ x ∈ IsTrivialOn D (l a) ∩ IsTrivialOn D (l b), approxClosure D η x (h *ᵥ D.y₀) → ∃ x' ∈ K a b, approxClosure D r x' x
  sub : ∀ a b, K a b ⊆ IsTrivialOn D (l a) ∩ IsTrivialOn D (l b)
def UniformApproximationBound2 : Prop := ∀ (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℝ) (η : ℝ), (∀ i, hasFamilySizeWithAdvice D (t i) ∧ t i * t i = 1 ∧ t i *ᵥ D.y₀ = D.y₀) →
  (∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0) → 0 < η → ∃ c : ℕ, ∀ k, c ≤ k → ∀ (Γ : Subgroup (GL (Fin D.n) ℝ)) Ω
    (ι : Type) [MulAction Γ ι] s l K (f : ι → Vec2 D.n ℝ → ℂ), IsCoveringData D t Ω η (1 / k) s l K →
    (∀ γ ∈ Γ, γ.1 ∈ FrameworkConditions D ∧ (∀ y ∈ Ω, γ.1 *ᵥ y ∈ Ω) ∧ ∀ y ∈ D.X, γ.1 *ᵥ y = y → γ = 1) →
    (∀ r, {γ ∈ Γ | approxClosure D r (γ.1 *ᵥ D.y₀) D.y₀}.Finite) →
    (∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * γ.1.1 = γ.1.1 * l a ∧
      ∀ y ∈ IsTrivialOn D (l a), f (γ • a) (γ.1.1 *ᵥ y) = D.idx5 (γ.1.1.map ofReal) y ^ k * f a y) →
    (∀ a, D.IsHolomorphicAtIdentity (f a) ∧ ∀ y ∈ IsTrivialOn D (l a), norm2 D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∃ u, D.IsHolomorphicAtIdentity u ∧ (∀ y ∈ D.X, norm2 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (γ.1 *ᵥ y) = D.idx5 (γ.1.map ofReal) y ^ k * u y) ∧
      ∀ a, ∀ y ∈ IsTrivialOn D (l a), (∀ x, approxClosure D 1 x y → x ∈ Ω) → norm2 D k (u - f a) y ≤ 1 / 2
def LipschitzNormBound : Prop := ∀ n, ∃ c : ℕ, ∀ D : Datum2, D.n ≤ n → ∀ t k f (r : ℝ), hasFamilySizeWithAdvice D t → t * t = 1 → D.IsHolomorphicAtIdentity f → 0 < k → 0 ≤ r →
  (∀ y ∈ IsTrivialOn D t, norm2 D k f y ≤ 1) → ∀ x ∈ IsTrivialOn D t, ∀ y ∈ IsTrivialOn D t, approxClosure D r x y → |norm2 D k f x - norm2 D k f y| ≤ c * k * r
def isLieEmbeddingWithBasepoint (D' : Datum2) (g : Matrix (Fin D'.n) (Fin D.n) ℝ) : Prop := g.rank = D.n ∧ D.n = D'.n ∧
  (∀ x, g * ad D.L ℝ x = ad D'.L ℝ (g *ᵥ x) * g) ∧ g *ᵥ D.y₀ ∈ D'.X
def pairReduction : Prop := ∀ D₀ m ρ ψ a z t₀ e, isIrreducibleDatum D₀ → Pair D₀ m ρ ψ a z t₀ e → ApproxStatement D₀ → ∀ n,
  ∃ 𝓜 : Finset (Σ D₁ : Datum2, Fin 2 → SquareMatrix D₁.n ℝ), (∀ p ∈ 𝓜, (∀ i, hasFamilySizeWithAdvice p.1 (p.2 i) ∧ p.2 i * p.2 i = 1 ∧ p.2 i *ᵥ p.1.y₀ = p.1.y₀) ∧
    ∀ v ∈ p.1.pp p.1.y₀, (∀ i, p.2 i *ᵥ v = -v) → v = 0) ∧ ∃ c : ℕ, ∀ D ι X, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X →
    ∃ p ∈ 𝓜, ∃ (g : Matrix _ _ ℝ) (t : Fin 2 → SquareMatrix D.n ℚ), isLieEmbeddingWithBasepoint p.1 D g ∧
      (∀ i, t i * ι = ι * t₀ i ∧ (∀ ω ∈ boundedIntegralGeneratorData D, ω * t i = t i * ω) ∧ realSquareMatrix (t i) * g = g * p.2 i) ∧ ∀ Z : ℕ, 0 < Z →
      ∃ l : {q : Fin 2 × SquareMatrix D.n ℚ // hasBoundedDenominator ((X + Z + 2) ^ c) q.2 ∧ ∃ α, D.EquivariantBasisChanges D α ∧ realSquareMatrix α ∈ FrameworkConditions D ∧ q.2 * α = α * t q.1} → _,
        (∀ q, realSquareMatrix q.1.2 * g = g * l q) ∧ IsCoveringData p.1 p.2 {y ∈ p.1.X | IsReduced2 D Z (g *ᵥ y)} 1 (1 / Z) (fun q => q.1.1) l
          fun q q' => {y ∈ IsTrivialOn p.1 (l q) ∩ IsTrivialOn p.1 (l q') | D.sd (g *ᵥ y) = 0 ∧ ∃ N ≤ (X + Z + 2) ^ c ^ 2, D.KernelTestBounds (g *ᵥ y) N}
def boundedQuotientFamily : Prop := ∀ n, ∃ c : ℕ, ∀ D : Datum2, D.n ≤ n → isIrreducibleDatum D → ∀ (t : SquareMatrix D.n ℚ) (B k κ : ℕ) f, D.EquivariantBasisChanges D t → t * t = 1 →
  hasBoundedDenominator B t → |(killingMatrix2 D.L ℤ).det| ≤ B → 0 < k → D.IsHolomorphicAtIdentity f → (∀ y ∈ IsTrivialOn D (realSquareMatrix t), norm2 D k f y ≤ 1 ∧ ∀ γ ∈ D.level2 B,
    γ.1.map Int.cast * t = t * γ.1.map Int.cast → f (act2 γ y) = D.idx5 (γ.1.map Int.cast) y ^ k * f y) →
  ∀ y ∈ IsTrivialOn D (realSquareMatrix t), ¬ IsReduced2 D ((B + k + κ + 2) ^ c) y → norm2 D k f y ≤ Real.exp (-κ)
def IsGenericPair : Prop := ∀ (D₁ : Datum2) (t₁ : SquareMatrix D₁.n ℝ) (P : SquareMatrix D₁.n ℝ), hasFamilySizeWithAdvice D₁ t₁ → t₁ * t₁ = 1 → t₁ *ᵥ D₁.y₀ = D₁.y₀ →
  (∀ W : Submodule ℝ (Vec2 D₁.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D₁.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₁.pp D₁.y₀, t₁ *ᵥ v = v → ad D₁.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P ≠ 0 → P * P = P →
  (∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) → ∃ c : ℕ, ∀ (D : Datum2) g (X Z k : ℕ) f, isIrreducibleDatum D → isLieEmbeddingWithBasepoint D₁ D g →
    (∀ ω : SquareMatrix D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D)) → |(killingMatrix2 D.L ℤ).det| ≤ X → 0 < k → D₁.IsHolomorphicAtIdentity f →
    (∀ y ∈ IsTrivialOn D₁ t₁, norm2 D₁ k f y ≤ 1) → ∀ x ∈ IsTrivialOn D₁ t₁, IsReduced2 D Z (g *ᵥ x) →
      ∃ y ∈ IsTrivialOn D₁ t₁, IsReduced2 D ((X + 2) ^ c) (g *ᵥ y) ∧ norm2 D₁ k f x ≤ (X + Z + 2) ^ (c * k) * norm2 D₁ k f y
def HasBoundedRepresentative {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, IsBoundedAlgebraic B (s * x i)
def HasCompatibleGaloisLift (B : ℕ) (t l : SquareMatrix D.n ℚ) : Prop := hasBoundedDenominator B l ∧ ∃ α, D.EquivariantBasisChanges D α ∧ realSquareMatrix α ∈ FrameworkConditions D ∧ l * α = α * t
def SubFamily (B : ℕ) (y : Vec2 D.n ℝ) : Prop := IsReduced2 D B y ∧ D.sd y = 0 ∧ ∃ N ≤ B, D.KernelTestBounds y N
def ExponentVector {D₀ : Datum2} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (t₀ : Fin 2 → SquareMatrix D₀.n ℚ) (t : Fin 2 → SquareMatrix D.n ℚ) : Prop :=
  ∀ i, t i * ι = ι * t₀ i ∧ ∀ ω ∈ boundedIntegralGeneratorData D, ω * t i = t i * ω
def existsGradedFamily : Prop := ∀ D₀ m ρ ψ a z t₀ e, isIrreducibleDatum D₀ → Pair D₀ m ρ ψ a z t₀ e → ∀ n, ∃ c w : ℕ, 0 < w ∧ ∀ D ι X t, isIrreducibleDatum D → D.n ≤ n →
  AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → ∃ fr : Fin 2 → SquareMatrix D.n ℚ → Vec2 D.n ℝ → ℂ,
    (∀ (D₁ : Datum2) g (t₁ : Fin 2 → SquareMatrix D₁.n ℝ), isLieEmbeddingWithBasepoint D₁ D g → (∀ i, realSquareMatrix (t i) * g = g * t₁ i) → g *ᵥ D₁.y₀ = reindexRat ι D₀.y₀ → ∃ η > 0,
      ∀ B h (l : Fin 2 → SquareMatrix D.n ℚ) (l₁ : Fin 2 → SquareMatrix D₁.n ℝ) y,
      h ∈ FrameworkConditions D₁ → (∀ i, HasCompatibleGaloisLift D B (t i) (l i) ∧ realSquareMatrix (l i) * g = g * l₁ i ∧ FormAlgebra D₁ η h (t₁ i) (l₁ i) ∧ reindexRat (l i) y = y) → SubFamily D B y →
        HasBoundedRepresentative ((X + B + 2) ^ c) fun i => fr i (l i) y) ∧
    ∀ i B l, HasCompatibleGaloisLift D B (t i) l → (∀ y, reindexRat l y = y → SubFamily D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.level2 3, HasBoundedRepresentative ((X + B + 2) ^ c)
        ![fr i (γ.1.map Int.cast * l * γ⁻¹.1.map Int.cast) (act2 γ y), D.idx5 (γ.1.map Int.cast) y ^ w * fr i l y]) ∧
      ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : Fin r → Vec2 D.n ℝ → ℂ,
        (∀ f, (D.IsHolomorphicAtIdentity f ∧ (∃ (C : ℝ) (j : ℕ), ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) ∧ ∀ γ ∈ D.level2 M,
          γ.1.map Int.cast * l = l * γ.1.map Int.cast → ∀ y ∈ IsTrivialOn D (realSquareMatrix l),
            f (act2 γ y) = D.idx5 (γ.1.map Int.cast) y ^ (w * k) * f y) ↔
          D.IsHolomorphicAtIdentity f ∧ ∃ f' ∈ Submodule.span ℂ (Set.range φ), Set.EqOn f f' (IsTrivialOn D (realSquareMatrix l))) ∧
        ∀ B', B ≤ B' → ∀ y, reindexRat l y = y → SubFamily D B' y →
          HasBoundedRepresentative ((X + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ · y)
def modularFormSpanningBound : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : Datum2) (X M : ℕ), D.n ≤ n → isIrreducibleDatum D → |(killingMatrix2 D.L ℤ).det| ≤ X → 0 < M → 3 ∣ M →
  M ≤ X → ∃ w r, 0 < w ∧ w₀ ∣ w ∧ w + r ≤ (X + 2) ^ c ∧ ∃ z : Vec2 D.n ℝ → Fin r → ℂ,
    (∀ f, D.IsAutomorphicForm M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
    (∀ y ∈ D.X, ∀ y' ∈ D.X, Siegel2.NonzeroScalarProportional (z y) (z y') → ∃ γ ∈ D.level2 M, y' = act2 γ y) ∧
    (∀ y, D.LocalModelGrowth y → ∀ s : ℂ, (∀ i, deriv (fun t => z (y t) i) 0 = s * z (y 0) i) →
      ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0) ∧ ∀ k, (∀ f, D.IsAutomorphicForm M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) ∧
      ∀ (j : ℕ) (f : Fin j → Vec2 D.n ℝ → ℂ), (∀ i, D.IsAutomorphicForm M (w * k) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
        j ≤ (X + 2) ^ c * (k + 1) ^ complexDimension2 D.L D.y₀
def boundedHeightBasis (S : Scheme2) : Prop := ∀ D₀ m ρ ψ a z t₀ e, isIrreducibleDatum D₀ → Pair D₀ m ρ ψ a z t₀ e → ApproxStatement D₀ → ∀ n, ∃ c w₀ : ℕ, 0 < w₀ ∧
  ∀ D ι X t M w, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → 0 < M → 3 ∣ M → 0 < w → w₀ ∣ w → (∃ f, D.IsAutomorphicForm M w f ∧
    ∃ y ∈ D.X, f y ≠ 0) → ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ), scaledOrbitSet D M w ((S.C D).θ M) z ∧
      LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
      (∀ B l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → z y ≠ 0 → HasBoundedRepresentative ((X + M + w + B + 2) ^ c) (z y)) ∧
      ∀ k f, D.IsAutomorphicForm M k f → (∀ l y, HasCompatibleGaloisLift D ((X + M + k + 2) ^ c) (t 0) l → reindexRat l y = y → SubFamily D ((X + M + k + 2) ^ c) y → f y = 0) →
        ∀ y ∈ D.X, f y = 0

end PureShimura2.W
