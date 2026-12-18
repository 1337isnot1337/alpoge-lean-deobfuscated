/- Reading edition
Defines geometricRatio weights, exponentialTail, and HarmonicDegreeBound with
CandidateExponents, LowSlotExponents, and ChartExponents. States without proof the mean,
tail, pole, and counting bounds, a q = 3 harmonicBalanceInstance, and two reductions.
-/

import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials

def tailLevelWeightedDegree (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def tailSlotDegree (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def geometricRatio (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def geometricWeightSum (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, geometricRatio p m T ^ tailLevelWeightedDegree p α
def exponentialTail (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def HarmonicDegreeBound (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * exponentialTail m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def meanWeightEstimate : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → geometricWeightSum p m T ≠ 0 ∧ geometricWeightSum p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (tailSlotDegree p α : ℝ≥0∞) * geometricRatio p m T ^ tailLevelWeightedDegree p α = ENNReal.ofReal μ * geometricWeightSum p m T

def tailWeightEstimate : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < tailSlotDegree p α then geometricRatio p m T ^ tailLevelWeightedDegree p α else 0) ≤ m * geometricRatio p m T ^ g * geometricWeightSum p m T

def poleTailEstimate : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < tailSlotDegree p x.2.2 then geometricRatio p m T ^ tailLevelWeightedDegree p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * exponentialTail m D i T) * geometricWeightSum p m T

abbrev CandidateExponents (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + tailSlotDegree p x.2.1 + tailSlotDegree p x.2.2 ≤ N * p ^ m}
abbrev LowSlotExponents (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + tailSlotDegree p x.2.1 < (D + i) * p ^ m}
abbrev ChartExponents (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < tailSlotDegree p x.2.1}

def countingInequality : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → HarmonicDegreeBound q m D i N T →
  q * (∑' x : LowSlotExponents p m D i, geometricRatio p m T ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) +
      ∑' x : ChartExponents p m D i, geometricRatio p m T ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2)) <
    ∑' x : CandidateExponents p m N, geometricRatio p m T ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2)

def harmonicBalanceInstance : Prop := ∀ h t : ℕ, 5 ≤ t →
  HarmonicDegreeBound 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def tailToPoleReduction : Prop := tailWeightEstimate → poleTailEstimate
def countingReduction : Prop := meanWeightEstimate → poleTailEstimate → countingInequality

end ArithmeticCore.AuxiliaryPolynomials
