/- Reading edition
States two hypotheses about a domain with arithmetic action, the existence of peaking
homogeneous coefficient approximations near each point, and a finite cover by monomial
charts carrying nonzero homogeneous functions.
-/

import P.PureShimura.A.AutomorphicFormGrowthInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2
open Filter Topology

def PeakingApproximationHypothesis : Prop := ∀ (D : Datum2) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : SquareMatrix D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  ‖D.idx5 g y₁‖ = blockMinGram D y₁ ∧ ∀ f ∈ D.polynomialGrowthFunctions, ∃ E : ℕ → Vec2 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.IsAutomorphicForm M k (E k) ∧ Control D k (E k)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.idx5 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.level2 M, act2 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (blockMinGram D y * blockMinGram D y₁) ^ k) atTop (𝓝 0)
def FiniteMonomialChartCover : Prop := ∀ (D : Datum2) (M : ℕ), 0 < M → 3 ∣ M → ∃ 𝒞 : Set D.NilpotentConeData, 𝒞.Finite ∧
  (∀ y ∈ D.X, ∃ γ ∈ D.level2 M, ∃ a ∈ 𝒞, act2 γ y ∈ a.set) ∧ ∀ a ∈ 𝒞, ∃ k f, 0 < k ∧ D.IsAutomorphicForm M k f ∧ ActiveKeysBounded a k f


end PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2
