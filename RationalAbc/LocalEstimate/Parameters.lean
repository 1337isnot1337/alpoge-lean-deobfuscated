import RationalAbc.Height
import RationalAbc.Weights.Coordinates
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Parameters of the local estimate

Reading edition of Alpöge–Anonymous–Claude, project 11.

There are b Witt coordinates in slots of depth at most n. The parameter
a controls the tails, e is the tolerance, and σ sets the scale. The region
used later has width Δ, and its second coordinate is truncated at R.
Keep the original field names so the geometric estimates can be read
directly against the definitions.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M31764 · lines 25–32
structure BoxParameters where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

-- Project 11 · P.M31216 · lines 125–126
-- The width Δ is the fraction e / (2b) of the displacement N.
def boxParameters (b n : ℕ) (a e σ : ℝ) : BoxParameters :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩

-- Project 11 · P.M31216 · lines 127–129
-- One factor per Witt coordinate, with variance proportional to its level plus one.
def massLowerBound {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : WittCoordIdx dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (WittCoordIdx dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

-- Project 11 · P.M31216 · lines 131–136
structure ScaleConditions (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  tolerance : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  large : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

-- Project 11 · P.M57609 · lines 39–41
def ScaleInequalities : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : BoxParameters), ScaleConditions b n a e σ → P = boxParameters b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3

-- Project 11 · P.M57609 · lines 98–101
def ExplicitHeightBounds : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = logRadius (c * n) → b = Fintype.card (WittCoordIdx dep) →
  F = auxiliaryHeight c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * massLowerBound dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

end RationalAbcReading.LocalEstimate
