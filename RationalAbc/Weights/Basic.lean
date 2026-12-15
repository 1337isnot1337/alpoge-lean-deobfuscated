import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import RationalAbc.Harmonic

/-!
# Two weights on a monomial

Project 11, P.M82031. Index the levels by k = j + 1, from 1 to m.
An exponent αⱼ contributes pᵏ αⱼ to the degree and k pᵏ αⱼ to the
exponent of the weight. The first number determines which indices are
admissible. The second determines how much mass each index contributes.

Write y = exp(−1/(T pᵐ)) and Z = ∑ α, y^(levelWeight p α), summed over
all exponent vectors. The mean and tail estimates both refer to the
degree under these same weights. The sums use extended nonnegative
reals, so they can be rearranged before proving that Z is finite.

Lines 11–13 of the original are exponentialTail and HarmonicBalance in
RationalAbc.Harmonic. The other declarations below use them directly.
-/

open scoped ENNReal BigOperators

noncomputable section

namespace RationalAbcReading.WeightedCount

-- Project 11 · P.M82031 · lines 7–10
def levelWeight (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def pDegree (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def weightBase (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def partitionSum (p m : ℕ) (T : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin m → ℕ, weightBase p m T ^ levelWeight p α

-- Project 11 · P.M82031 · lines 15–25
-- Recording the identity for the first moment avoids division by Z.
def MeanLowerBound : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T →
  partitionSum p m T ≠ 0 ∧ partitionSum p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (pDegree p α : ℝ≥0∞) * weightBase p m T ^ levelWeight p α = ENNReal.ofReal μ * partitionSum p m T

-- The threshold g is strict. The bound applies for every natural g.
def TailBound : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < pDegree p α then weightBase p m T ^ levelWeight p α else 0) ≤
    m * weightBase p m T ^ g * partitionSum p m T

-- Sum over the thresholds D pᵐ + (a + 1)(i pᵐ + s), for a,s ≥ 0.
def ExcessBound : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < pDegree p x.2.2 then weightBase p m T ^ levelWeight p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * exponentialTail m D i T) * partitionSum p m T

-- Project 11 · P.M82031 · lines 27–36
-- The free natural coordinate accounts for the degree still available.
abbrev MonomialIndex (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + pDegree p x.2.1 + pDegree p x.2.2 ≤ N * p ^ m}

-- For each of q substitutions, exclude these two families of indices.
abbrev LowDegreeIndex (p m D i : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + pDegree p x.2.1 < (D + i) * p ^ m}

-- The multiplier starts at 2. The term at 1 is accounted for by the mean.
abbrev ExcessIndex (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < pDegree p x.2.1}

-- The two copies of the exponent vector contribute multiplicatively.
def WeightedDimensionBound : Prop :=
  ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → HarmonicBalance q m D i N T →
  q * (∑' x : LowDegreeIndex p m D i, weightBase p m T ^ (levelWeight p x.1.2.1 + levelWeight p x.1.2.2) +
      ∑' x : ExcessIndex p m D i, weightBase p m T ^ (levelWeight p x.1.2.1 + levelWeight p x.1.2.2)) <
    ∑' x : MonomialIndex p m N, weightBase p m T ^ (levelWeight p x.1.2.1 + levelWeight p x.1.2.2)

-- Project 11 · P.M82031 · lines 38–42
-- P.M53904 uses this second choice of parameters for its certificate family.
-- The rational abc cutoff uses dyadic_balance instead.
def CertificateScaleBalance : Prop := ∀ h t : ℕ, 5 ≤ t →
  HarmonicBalance 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def ExcessFromTail : Prop := TailBound → ExcessBound
def DimensionFromMeanAndExcess : Prop := MeanLowerBound → ExcessBound → WeightedDimensionBound

end RationalAbcReading.WeightedCount
