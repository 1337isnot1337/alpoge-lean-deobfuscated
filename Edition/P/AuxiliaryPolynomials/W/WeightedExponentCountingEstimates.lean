/- Reading edition
Defines exponential weights on digit exponent vectors, a tail correction term and a
harmonic balance condition, and states mean, tail and pole estimates leading to a strict
weighted counting inequality.
-/

import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials

def residueRatio (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def model_integral_le_pow (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def ratio_const_of_sq_eq (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def total_layout_size_le (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, ratio_const_of_sq_eq p m T ^ residueRatio p α
def exponentialTail (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def HarmonicDegreeBound (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * exponentialTail m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def meanWeightEstimate : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → total_layout_size_le p m T ≠ 0 ∧ total_layout_size_le p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (model_integral_le_pow p α : ℝ≥0∞) * ratio_const_of_sq_eq p m T ^ residueRatio p α = ENNReal.ofReal μ * total_layout_size_le p m T

def tailWeightEstimate : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < model_integral_le_pow p α then ratio_const_of_sq_eq p m T ^ residueRatio p α else 0) ≤ m * ratio_const_of_sq_eq p m T ^ g * total_layout_size_le p m T

def poleTailEstimate : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < model_integral_le_pow p x.2.2 then ratio_const_of_sq_eq p m T ^ residueRatio p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * exponentialTail m D i T) * total_layout_size_le p m T

abbrev PointIndex (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + model_integral_le_pow p x.2.1 + model_integral_le_pow p x.2.2 ≤ N * p ^ m}
abbrev ActiveKeysBounded (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + model_integral_le_pow p x.2.1 < (D + i) * p ^ m}
abbrev ChartExponents (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < model_integral_le_pow p x.2.1}

def countingInequality : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → HarmonicDegreeBound q m D i N T →
  q * (∑' x : ActiveKeysBounded p m D i, ratio_const_of_sq_eq p m T ^ (residueRatio p x.1.2.1 + residueRatio p x.1.2.2) +
      ∑' x : ChartExponents p m D i, ratio_const_of_sq_eq p m T ^ (residueRatio p x.1.2.1 + residueRatio p x.1.2.2)) <
    ∑' x : PointIndex p m N, ratio_const_of_sq_eq p m T ^ (residueRatio p x.1.2.1 + residueRatio p x.1.2.2)

def harmonicBalanceInstance : Prop := ∀ h t : ℕ, 5 ≤ t →
  HarmonicDegreeBound 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def tailToPoleReduction : Prop := tailWeightEstimate → poleTailEstimate
def countingReduction : Prop := meanWeightEstimate → poleTailEstimate → countingInequality

end ArithmeticCore.AuxiliaryPolynomials
