/- Reading edition
Defines polynomial cycles with marked critical points, residue pushforwards, disk
expansion factors, determinant expressions and nonarchimedean conditions on orbit
distances and multipliers.
-/

import Mathlib

noncomputable section

open Polynomial Finset Function
open scoped Classical

namespace ArithmeticCore.DiscreteRankOneValuation

structure NonarchimedeanTrivialOnNaturals {L : Type} [Field L] (v : AbsoluteValue L ℝ) : Prop where
  latticeUltralimit : IsNonarchimedean v
  nat : ∀ m : ℕ, m ≠ 0 → v (m : L) = 1

section Points
variable {L ι : Type} [Field L] [Fintype ι] (v : AbsoluteValue L ℝ) (B : ι → L)

def partialFractionSum (r : ι → L) (z : L) : L := ∑ p, r p / (z - B p)
def distanceToPoles (z : L) : ℝ := ⨅ p, v (z - B p)
def HasWeightedPartialFractionBound (r : ι → L) (κ : ℝ) : Prop := ∀ z, (∀ p, z ≠ B p) → v (partialFractionSum B r z) * distanceToPoles v B z ^ 2 ≤ κ
def IsNonexpandingOnPoints (β : ι → L) : Prop := ∀ p q, v (β p - β q) ≤ v (B p - B q)
end Points

def augmentedCoeffDet {L : Type} [Field L] {e : ℕ} (f : L[X]) (g : Fin e → L[X]) : L :=
  (Matrix.of fun (i j : Fin (e + 2)) =>
    ((Fin.cons (1 - derivative f) (Fin.cons (f - X * derivative f) g : Fin (e + 1) → L[X]) :
      Fin (e + 2) → L[X]) i).coeff j).det

structure PolynomialCycle (L : Type) [Field L] (e n : ℕ) where
  f : L[X]
  x : ZMod n → L
  pos : 1 ≤ e
  two : 2 ≤ n
  deg : f.natDegree = e + 1
  inj : Injective x
  step : ∀ a, f.eval (x a) = x (a + 1)

namespace PolynomialCycle
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : PolynomialCycle L e n)

def orbitDerivative (a : ZMod n) : L := (derivative Z.f).eval (Z.x a)
def convolveMatrix : L := ∏ a, Z.orbitDerivative a
def IsCycleDeformation (g : L[X]) (β : ZMod n → L) : Prop :=
  g.natDegree ≤ e + 1 ∧ ∀ a, β (a + 1) = g.eval (Z.x a) + Z.orbitDerivative a * β a
def differenceProduct2 (S : Finset (ZMod n)) : L := ∏ a ∈ S, ∏ b ∈ S with a.val < b.val, (Z.x a - Z.x b)
def remainingIndices (p : ZMod n × Finset (ZMod n)) : Finset (ZMod n) := ((univ \ p.2).erase p.1).erase (p.1 + 1)
def pairFactor3 (p : ZMod n × Finset (ZMod n)) : L := Z.differenceProduct2 p.2 * ∏ t ∈ remainingIndices p, Z.orbitDerivative t
end PolynomialCycle

def admissiblePairs (e n : ℕ) [NeZero n] : Finset (ZMod n × Finset (ZMod n)) :=
  {p | #p.2 = e + 1 ∧ p.1 ∉ p.2 ∧ p.1 + 1 ∉ p.2}
def IsAdmissibleSubset (e n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0, S) ∈ admissiblePairs e n ∧ (Even n → ∃ j ∈ S, j + (n / 2 : ℕ) ∈ S)
def pairExponent (e n : ℕ) [NeZero n] : ℕ := #(admissiblePairs e n) * (n + 1)

namespace PolynomialCycle
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : PolynomialCycle L e n) (v : AbsoluteValue L ℝ)

def theta8 (S : Finset (ZMod n)) : L :=
  (∏ j, Z.pairFactor3 (j, S.image (· + j))) * (1 - Z.convolveMatrix⁻¹) ^ (n - (e + 3))
def weightedThetaProduct (S : Finset (ZMod n)) : L := Z.theta8 S ^ #(admissiblePairs e n) * ∏ p ∈ admissiblePairs e n, Z.pairFactor3 p
def o153732 (a : ZMod n) : ℝ := ⨅ b : {b // b ≠ a}, v (Z.x a - Z.x b)
def HasGoodReduction5 : Prop := (∀ k, v (Z.f.coeff k) ≤ 1) ∧ v Z.f.leadingCoeff = 1 ∧ (∀ a, v (Z.x a) ≤ 1) ∧
  ∀ a b, a ≠ b → v (Z.x a - Z.x b) = 1
end PolynomialCycle

structure CycleWithMarkedCriticalPoints (L : Type) [Field L] (e n : ℕ) extends PolynomialCycle L e n where
  c : Fin e → L
  split : derivative f = C ((e + 1 : ℕ) * f.leadingCoeff) * ∏ j, (X - C (c j))
  pairwise_first_rows_independent : Injective (Sum.elim x fun j => f.eval (c j))

namespace CycleWithMarkedCriticalPoints
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : CycleWithMarkedCriticalPoints L e n) (v : AbsoluteValue L ℝ)

def B : ZMod n ⊕ Fin e → L := Sum.elim Z.x fun j => Z.f.eval (Z.c j)
def ext (g : L[X]) (β : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim β fun j => g.eval (Z.c j)
def push (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim (fun a => r (a - 1) / Z.orbitDerivative (a - 1))
  fun j => partialFractionSum Z.x r (Z.c j) / (derivative (derivative Z.f)).eval (Z.c j)
def residuePushDefect (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim r 0 - Z.push r
def criticalVandermonde : L := ∏ i, ∏ j with i < j, (Z.c i - Z.c j)
def criticalValueSeparation (j : Fin e) : ℝ :=
  ⨅ p : {p : ZMod n ⊕ Fin e // ∀ i, p = Sum.inr i → i < j}, v (Z.B (Sum.inr j) - Z.B p)
def diskExpansionFactor (z : L) (s : ℝ) : ℝ := v Z.f.leadingCoeff * ∏ j, max s (v (z - Z.c j))
def imported_height_final_tail (z : L) (s : ℝ) : ℝ := s * Z.diskExpansionFactor v z s
def criticalPointCount (z : L) (s : ℝ) : ℕ := #{j | v (z - Z.c j) ≤ s}
def bound : ℝ := v Z.f.leadingCoeff ^ 2 * (∏ j, Z.criticalValueSeparation v j) / (v Z.convolveMatrix * v Z.criticalVandermonde)
def pairExpansionProduct (p : ZMod n × Finset (ZMod n)) : ℝ :=
  Z.diskExpansionFactor v (Z.x p.1) (v (Z.x p.1 - Z.x (p.1 + 1))) * ∏ t ∈ PolynomialCycle.remainingIndices p, Z.diskExpansionFactor v (Z.x t) (Z.o153732 v t)
def HasBalancedDiskCounts (S : Finset (ZMod n)) : Prop := ∀ a s, 0 < s →
  #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.criticalPointCount v (Z.x a) s ∨ #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.criticalPointCount v (Z.x a) s + 1
def Top (r : ZMod n → L) (M : ℝ) (a : ZMod n) (s : ℝ) : Prop :=
  0 < s ∧ ∃ z, v (z - Z.x a) = s ∧ distanceToPoles v Z.x z = s ∧ v (partialFractionSum Z.x r z) * s ^ 2 = M
structure StrictPushforwardBound (r : ZMod n → L) (M : ℝ) : Prop where
  sum : ∑ a, r a = 0
  small : HasWeightedPartialFractionBound v Z.x r M
  hDetPair : ∃ κ, 0 ≤ κ ∧ κ < M ∧ HasWeightedPartialFractionBound v Z.B (Z.residuePushDefect r) κ
structure ImportedChain (radius2 : ZMod n → ℝ) : Prop where
  val : ∀ a, ∃ s : L, s ≠ 0 ∧ v s = radius2 a
  step : ∀ a, Z.imported_height_final_tail v (Z.x a) (radius2 a) = radius2 (a + 1)
  exists_bounded_critical_value_poly : ∃ a, 0 < Z.criticalPointCount v (Z.x a) (radius2 a)
structure Integral (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  pair : ∀ a b, a ≠ b → ∃ z : ℤ, v (Z.x a - Z.x b) = q ^ z
  orbitDerivative : ∀ a, ∃ z : ℤ, v (Z.orbitDerivative a) = q ^ z
  diskExpansionFactor : ∀ a b, a ≠ b → ∃ z : ℤ, Z.diskExpansionFactor v (Z.x a) (v (Z.x a - Z.x b)) = q ^ z
structure WeightedCycleHypotheses (q W : ℝ) : Prop where
  pairModel_property : NonarchimedeanTrivialOnNaturals v
  three : 2 ≤ e
  long : e + 3 ≤ n
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  int : Z.Integral v q
  exists_uniform_multiplier_of_lifts : ∃ t : L, v t = q
  pow : ∃ z : ℤ, W = q ^ z
  le : W ≤ Z.bound v
  good : Z.HasGoodReduction5 v → W ≤ q
def size (W : ℝ) (p : ZMod n × Finset (ZMod n)) : ℝ :=
  W * v (Z.differenceProduct2 p.2) * ∏ t ∈ PolynomialCycle.remainingIndices p, Z.diskExpansionFactor v (Z.x t) (Z.o153732 v t)
def IsResidueCycleWithMultiplierBound (q : ℝ) (m : ℕ) : Prop := m ∣ n ∧ e + 1 ≤ m ∧ m < n ∧ (∀ a, v (Z.x a) ≤ 1) ∧ (∀ a, v (Z.orbitDerivative a) = 1) ∧
  (∀ a b, v (Z.x a - Z.x b) < 1 ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧ v (Z.convolveMatrix - 1) ≤ q ^ (n / m)
end CycleWithMarkedCriticalPoints

end ArithmeticCore.DiscreteRankOneValuation
