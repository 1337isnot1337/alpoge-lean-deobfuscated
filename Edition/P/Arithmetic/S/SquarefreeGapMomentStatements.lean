/- Reading edition
Defines statements on gaps between consecutive squarefree numbers, including basic gap
bounds, a splitting of the moment average, a tail estimate for large gaps, and an explicit
Cauchy modulus yielding a limit.
-/

module
public import P.Arithmetic.L.LongNonsquarefreeRunCounts
public import P.Arithmetic.S.SquarefreeGapDensityCauchyEstimates

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open Filter Topology

def SquarefreeGapBounds : Prop := ∀ m : ℕ, 1 ≤ m → 1 ≤ nextSquarefreeGap m ∧ nextSquarefreeGap m ≤ m

def GapBoundsFromShortRuns : Prop := SquarefreeGapLengthBound → SquarefreeGapBounds

def GapMomentSplitIdentity : Prop :=
  ∀ (A : ℝ) (G N : ℕ),
    squarefreeGapMoment A N =
      (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
          ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ)) / N +
        (∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < nextSquarefreeGap m, (nextSquarefreeGap m : ℝ) ^ A) / N

def GapMomentSplitFromHyps : Prop := SquarefreeGapMomentReindexing → SquarefreeGapBounds → GapMomentSplitIdentity

def LargeGapMomentTailBound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ G N : ℕ, 1 ≤ G →
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < nextSquarefreeGap m, (nextSquarefreeGap m : ℝ) ^ A ≤
      (gapBaseConstant c (a + 2) : ℝ) ^ (a + 1) +
        2 ^ (a + 3) * (2 * (gapMomentFactor (a + 2) : ℝ)) * N / G

def LargeGapTailFromHyps : Prop :=
  ∀ c : ℕ → ℕ → ℕ, LongRunCountBound c → NextSquarefreeGapCharacterization → SquarefreeGapBounds → ReciprocalSquareTailBound →
    LargeGapMomentTailBound c

def GapMomentAverageCauchy (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ j N N' : ℕ, gapMomentConstant c a j ≤ N →
    gapMomentConstant c a j ≤ N' → |squarefreeGapMoment A N - squarefreeGapMoment A N'| ≤ 1 / ((j : ℝ) + 1)

def GapMomentCauchyFromHyps : Prop :=
  ∀ c : ℕ → ℕ → ℕ, GapMomentSplitIdentity → LargeGapMomentTailBound c → SquarefreeGapDensityCauchy → GapMomentAverageCauchy c

def CauchyModulusLimit : Prop :=
  ∀ (u : ℕ → ℝ) (M : ℕ → ℕ),
    (∀ j N N' : ℕ, M j ≤ N → M j ≤ N' → |u N - u N'| ≤ 1 / ((j : ℝ) + 1)) →
      ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ ∀ j N : ℕ, M j ≤ N → |u N - L| ≤ 1 / ((j : ℝ) + 1)

def momentModulusComputable : Prop :=
  ∀ c : ℕ → ℕ → ℕ, Computable₂ c → Computable₂ (gapMomentConstant c)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
