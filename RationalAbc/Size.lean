import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding the size of the auxiliary problem

For j ≥ 2, put L = 4j − ⌊j/11⌋ − 2 and m = 2^L. The size has two main
contributions, a polynomial in the rank and degree and a certificate term
containing (2m)!. We put both under the same power of two. The final three
bits absorb their sum, the factor of four and the additive constant.
-/

namespace RationalAbcReading

-- Project 11 · P.M18430 · lines 5–5
def certificateDegreeBound (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

-- Project 11 · P.M41697 · lines 32–32
def requiredSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

-- Project 11 · P.M09223 · lines 24–30
def depthExponent (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ depthExponent j
def rankParameter (j : ℕ) : ℕ := 600 * j
def scaleParameter (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def degreeParameter (j : ℕ) : ℕ := 10 * scaleParameter j * (2 * depthExponent j + 5)
def ambientDegree (j : ℕ) : ℕ := 2 * degreeParameter j + 77 * scaleParameter j
def instanceSize (j : ℕ) : ℕ := requiredSize (rankParameter j) (ambientDegree j) (certificateDegreeBound 2 (depth j) (ambientDegree j))

-- Project 11 · P.M09223 · lines 31–31
def cutoffAt (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * rankParameter j + 5) 2 (depth j + 1) (instanceSize j) + 2

-- Project 11 · P.M09223 · lines 51–51
def SizeBound : Prop := ∀ j : ℕ, 2 ≤ j → instanceSize j ≤ 2 ^ (48 * j * (depth j + 1))

-- Project 11 · P.M58480 · lines 6–93
private lemma depthExponent_bounds {j : ℕ} (hj : 2 ≤ j) :
    6 ≤ depthExponent j ∧ depthExponent j + 2 ≤ 4 * j ∧ j ≤ depthExponent j := by
  unfold depthExponent; omega

private lemma linear_le_two_pow (L : ℕ) : 2 * L + 5 ≤ 2 ^ (L + 3) := by
  have h := Nat.lt_two_pow_self (n := L)
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; omega

-- The degree is a quadratic factor in m + 1 times a linear factor in L.
private lemma ambientDegree_le_two_pow (L : ℕ) :
    2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2) ≤ 2 ^
        (3 * L + 16) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hU : 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ (2 * L + 8) := by
    have : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    calc 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ 6 * (2 ^ (L + 1)) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (2 * L + 8) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hA : 20 * (2 * L + 5) + 77 ≤ 2 ^ (L + 8) := by
    have := linear_le_two_pow L
    rw [pow_add] at this ⊢; omega
  calc 2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2)
      = 40 * (2 ^ L + 1) ^ 2 * (20 * (2 * L + 5) + 77) := by ring
    _ ≤ 2 ^ (2 * L + 8) * 2 ^ (L + 8) := Nat.mul_le_mul hU hA
    _ = 2 ^ (3 * L + 16) := by rw [← pow_add]; ring_nf

-- Bound (2m)! by (2m)^(2m), then add the binary exponents of the factors.
private lemma certificateDegree_le_two_pow (L N : ℕ) (hN : N ≤ 2 ^ (3 * L + 16)) :
    certificateDegreeBound 2 (2 ^ L) N ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := by
  unfold certificateDegreeBound
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 3) = 8 * 2 ^ L := by ring
  have hDouble : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have ha : 2 * (2 ^ L + 1) + 2 ≤ 2 ^ (L + 3) := by omega
  have hf : (2 * 2 ^ L).factorial ≤ 2 ^ ((L + 1) * (2 * 2 ^ L)) := by
    calc (2 * 2 ^ L).factorial ≤ (2 * 2 ^ L) ^ (2 * 2 ^ L) := Nat.factorial_le_pow _
      _ = 2 ^ ((L + 1) * (2 * 2 ^ L)) := by rw [pow_mul 2 (L + 1), ← hDouble]
  have hp : (N + 1) ^ (2 * 2 ^ L) ≤ (2 ^ (3 * L + 17)) ^ (2 * 2 ^ L) := Nat.pow_le_pow_left hN1 _
  calc (2 * (2 ^ L + 1) + 2) * N * (2 * 2 ^ L).factorial * (N + 1) ^ (2 * 2 ^ L)
      ≤ 2 ^ (L + 3) * 2 ^ (3 * L + 16) * 2 ^ ((L + 1) * (2 * 2 ^ L)) * (2 ^ (3 * L + 17)) ^
          (2 * 2 ^ L) := by
        gcongr
    _ = 2 ^ (L + 3 + (3 * L + 16) + (L + 1) * (2 * 2 ^ L) + (3 * L + 17) * (2 * 2 ^ L)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.pow_le_pow_right
        (by norm_num) (by ring_nf; omega)

-- Both contributions must fit within 48j(m + 1) bits.
theorem instanceSize_bound : SizeBound := by
  intro j hj
  obtain ⟨hMinExponent, h4, hjLeExponent⟩ := depthExponent_bounds hj
  have hN := ambientDegree_le_two_pow (depthExponent j)
  have hs : instanceSize j = (600 * j + 2) ^ 3 * (2 * (10 * (40 * (2 ^ depthExponent j + 1) ^ 2) *
      (2 * depthExponent j + 5)) +
      77 * (40 * (2 ^ depthExponent j + 1) ^ 2) + 1) + 4 * certificateDegreeBound 2 (2 ^ depthExponent j)
      (2 * (10 * (40 * (2 ^ depthExponent j + 1) ^ 2) * (2 * depthExponent j + 5)) + 77 *
          (40 * (2 ^ depthExponent j + 1) ^ 2)) + 2 :=
    rfl
  rw [hs, show depth j = 2 ^ depthExponent j from rfl]
  -- Use L and N as independent variables for the remaining inequalities.
  generalize 2 * (10 * (40 * (2 ^ depthExponent j + 1) ^ 2) * (2 * depthExponent j + 5)) +
    77 * (40 * (2 ^ depthExponent j + 1) ^ 2) = N at hN ⊢
  generalize depthExponent j = L at *
  have hκ := certificateDegree_le_two_pow L N hN
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hExponentLtDepth : L < 2 ^ L := Nat.lt_two_pow_self
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 10) = 1024 * 2 ^ L := by ring
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have hr : 600 * j + 2 ≤ 2 ^ (L + 10) := by omega
  have hE : 6 * L + 47 ≤ (4 * L + 19) * (2 * 2 ^ L + 1) := by nlinarith
  have hF : (4 * L + 19) * (2 * 2 ^ L + 1) + 3 ≤ 48 * j * (2 ^ L + 1) := by
    generalize 2 ^ L = d at *
    have hMinTimesDepth : 6 * d ≤ L * d := Nat.mul_le_mul_right d hMinExponent
    have hExponentBudget : (L + 2) * (d + 1) ≤ 4 * j * (d + 1) := Nat.mul_le_mul_right (d + 1) h4
    nlinarith
  have hPolynomialPart : (600 * j + 2) ^ 3 * (N + 1) ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) :=
    calc (600 * j + 2) ^ 3 * (N + 1) ≤ (2 ^ (L + 10)) ^ 3 * 2 ^ (3 * L + 17) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hN1
      _ = 2 ^ (6 * L + 47) := by
        have h : (L + 10) * 3 + (3 * L + 17) = 6 * L + 47 := by ring
        rw [← pow_mul, ← pow_add, h]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hE
  have hPowPos : 1 ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.one_le_two_pow
  have hDouble : 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) = 8 * 2 ^
      ((4 * L + 19) * (2 * 2 ^ L + 1)) := by ring
  calc _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hF

end RationalAbcReading
