import RationalAbc.Weights.Filtration
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Weighted shifts and triangular translations

Project 11, Q.M94296 and Q.M32042. Reading of Alpöge–Anonymous–Claude.
UpperWeight bounds the largest monomial weight. LowerOrder bounds
the smallest from below. Both predicates hold for zero.

A triangular translation changes a variable only by terms of lower rank.
A shift adds an auxiliary parameter, which costs one unit of weight.
Its linear coefficient must detect each irreducible for at least one
choice of shift. These laws will produce a second polynomial relatively
prime to the first, losing only a controlled amount of order.

The filtration, the two Witt degree bounds and the frame operations
are shared with the weighted count proof. The frame and counting
definitions are included to locate the other uses of the same digits.
-/

open RationalAbcReading.WeightedCount.Support

namespace RationalAbcReading.Preliminary.GridShift
variable {σ R : Type*} [CommSemiring R]

theorem zero_coefficient (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl

theorem coeff_eq_of_eq (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) : P.coeff a = Q.coeff a := by rw [h]

end RationalAbcReading.Preliminary.GridShift

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open MvPolynomial
open scoped Polynomial ENNReal

def UpperWeight {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (N : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, Finsupp.weight w a ≤ N

def LowerOrder {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (s : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, s ≤ Finsupp.weight w a

abbrev Digit (n : ℕ) := Fin n × ℕ

def cost (p : ℕ) {n : ℕ} (v : Digit n) : ℕ := p ^ v.2
def slotCost (p : ℕ) {n : ℕ} (i : Fin n) (v : Digit n) : ℕ := if v.1 = i then p ^ v.2 else 0
def higherSlotCost (p : ℕ) {n : ℕ} (i : Fin n) (v : Digit n) : ℕ := if v.1 = i ∧ v.2 ≠ 0 then p ^ v.2 else 0
def firstDigitCost {n : ℕ} (i : Fin n) (v : Digit n) : ℕ := if v = (i, 0) then 1 else 0
def levelCost (p : ℕ) {n : ℕ} (v : Digit n) : ℕ := (v.2 + 1) * p ^ v.2
def adjustedLevelCost (p : ℕ) {n : ℕ} (v : Digit n) : ℕ := if v.2 = 0 then 1 else v.2 * p ^ v.2
def rank {n : ℕ} (v : Digit n) : ℕ := v.2 * n + v.1

section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def digitVariables (R : Type*) [CommRing R] (i : Fin n) : WittVector p (MvPolynomial (Digit n) R) :=
  WittVector.mk p fun j => X (i, j)

def evaluateDigits {p : ℕ} (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (z : Fin n → WittVector p S) : MvPolynomial (Digit n) k →ₐ[k] S :=
  aeval fun v => (z v.1).coeff v.2

def unitSubstitution {S : Type*} [CommRing S] (e : Fin n → ℕ) (i0 : Fin n) (y : Digit n → S) (i : Fin n) :
    WittVector p S :=
  WittVector.teichmuller p (y (i, 0)) * unitVector p (fun j => y (i0, j)) ^ e i *
    (if i = i0 then 1 else unitVector p fun j => y (i, j))

def trans {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] (z : Fin n → WittVector p k) :
    MvPolynomial (Digit n) k →ₐ[k] MvPolynomial (Digit n) k :=
  evaluateDigits k fun i => mapCoefficients p k _ (z i) + digitVariables p k i

def shift (k : Type*) [CommRing k] (i : Fin n) :
    MvPolynomial (Digit n) k →ₐ[k] (MvPolynomial (Digit n) k)[X] :=
  evaluateDigits k fun i' => WittVector.map Polynomial.C (digitVariables p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0

structure FrameBounds {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    (B' : β → Matrix (Fin n) (Fin n) (WittVector p k)) (m μ₁ μ₂ T : ℕ)
    (P : MvPolynomial (Digit n) k) : Prop where
  ne : P ≠ 0
  supp : P ∈ supported k {v : Digit n | v.2 ≤ m}
  deg : UpperWeight (cost p) (n * μ₂) P
  up : ∀ b i, UpperWeight (slotCost p i) μ₂ (evaluateDigits k (applyFrame (B' b) (digitVariables p k)) P)
  lo : ∀ b e i0 i, LowerOrder (firstDigitCost i) μ₁
    (evaluateDigits k (applyFrame (B' b) (unitSubstitution p e i0 (X : Digit n → MvPolynomial (Digit n) k))) P)
  pole : ∀ b e i0, UpperWeight (higherSlotCost p i0) (μ₂ + 2 * T * ∑ i, e i)
    (evaluateDigits k (applyFrame (B' b) (unitSubstitution p e i0 (X : Digit n → MvPolynomial (Digit n) k))) P)
end Witt

section Abstract
variable {σ α k : Type*} [CommRing k]

def Triangular (rk : σ → ℕ) (τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  ∀ v, τ (X v) - X v ∈ supported k {u | rk u < rk v}

-- The homogeneity equation counts the parameter exponent as well.
structure ShiftLaws (w rk : σ → ℕ) (T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) : Prop where
  weight_pos : ∀ v, 0 < w v
  rank_injective : Function.Injective rk
  zero : ∀ i P, (T i P).coeff 0 = P
  hom : ∀ i v a, ∀ c ∈ ((T i (X v)).coeff a).support, Finsupp.weight w c + a = w v
  supp : ∀ i v a, (T i (X v)).coeff a ∈ supported k {u | rk u ≤ rk v}
  ker : ∀ F, Irreducible F → ∃ i, (T i F).coeff 1 ≠ 0

def CommutesWithShift (T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X])
    (τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  ∀ i P a, τ ((T i P).coeff a) = (T i (τ P)).coeff a
end Abstract

section Count
abbrev Exponent (n m : ℕ) := Fin n × Fin (m + 1) → ℕ

def Exponent.wt {n m : ℕ} (w : Digit n → ℕ) (a : Exponent n m) : ℕ := ∑ v, a v * w (v.1, v.2.val)

open Classical in
def weightedMass {n m : ℕ} (x : ℝ≥0∞) (w : Digit n → ℕ) (A : Exponent n m → Prop) : ℝ≥0∞ :=
  ∑' a : Exponent n m, if A a then x ^ a.wt w else 0
end Count

end RationalAbcReading.Preliminary.GridShift
