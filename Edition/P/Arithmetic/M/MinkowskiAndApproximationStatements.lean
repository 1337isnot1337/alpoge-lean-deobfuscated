/- Reading edition
States a Minkowski type existence of small nonzero ideal elements, the existence of
approximation constants polynomial in the discriminant, and the reduced basis existence
statement for lattices.
-/

module
public import P.Arithmetic.P.PlaceSeminormsAndApproximation

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

open NumberField Module
open scoped nonZeroDivisors

def minkowskiIdealPoint : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : InfinitePlace K → ℝ), (∀ w, 0 < t w) →
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * Real.sqrt |(discr K : ℝ)| <
      ∏ w, t w ^ w.mult →
    ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧ ∀ w, w a < t w

def approximationConstantsExist : Prop :=
  ∃ c : ℕ → ℕ, ∀ (K : Type) [Field K] [NumberField K], ∃ κ : ℝ, 1 ≤ κ ∧
    κ ≤ c (finrank ℚ K) * ((discr K).natAbs : ℝ) ^ c (finrank ℚ K) ∧ integralApproximation K κ ∧
    simultaneousDirichlet K (⌈8 * κ⌉₊ ^ finrank ℚ K) ∧ smallResidueRepresentatives K κ

def DiscriminantBoundedLatticeBasis : Prop :=
  ∃ c : ℕ → ℕ → ℕ, ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E] (N : PlaceNorm K E) (M : Submodule (𝓞 K) E),
    M.FG → Submodule.span K (M : Set E) = ⊤ →
    ∃ (b : Basis (Fin (finrank K E)) K E) (lam : Fin (finrank K E) → ℝ) (N₀ : ℕ) (C : ℝ),
      (∀ a, b a ∈ M) ∧ (∀ a, 0 < lam a) ∧ 0 < N₀ ∧
      (∀ s ∈ M, ∀ a, IsIntegral ℤ ((N₀ : K) * b.repr s a)) ∧
      (∀ a w, N.toFun w (b a) ≤ lam a) ∧
      (∀ a w s, w (b.repr s a) * lam a ≤ C * N.toFun w s) ∧
      (N₀ : ℝ) ≤ c (finrank K E) (finrank ℚ K) *
        ((discr K).natAbs : ℝ) ^ c (finrank K E) (finrank ℚ K) ∧
      C ≤ c (finrank K E) (finrank ℚ K) * ((discr K).natAbs : ℝ) ^ c (finrank K E) (finrank ℚ K)

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
