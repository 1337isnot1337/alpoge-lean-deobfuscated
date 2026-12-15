/- Reading edition
Combines the prime factorization formula for the divisor count with an exponent rescaling
inequality to derive a bound involving the absolute Weierstrass discriminant.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

public section

namespace ArithmeticResults

open StatementData Real

private lemma prod_factorization_add_one_eq_card (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (n.factorization p + 1) = n.divisors.card :=
  (Nat.card_divisors hn).symm

private lemma seventh_power_rpow_rescale {C N : ℝ} (hC : 1 ≤ C) (hN : 0 ≤ N) (m : ℕ) :
    (C * N ^ (7 : ℝ)) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C * N ^ (1 / ((m : ℝ) + 1)) := by
  have hk : (0 : ℝ) < ((7 * m + 7 : ℕ) : ℝ) := by positivity
  have hPowAux : 0 ≤ N ^ (7 : ℝ) := rpow_nonneg hN _
  rw [mul_rpow (by linarith) hPowAux, ← rpow_mul hN]
  have he : (7 : ℝ) * (1 / ((7 * m + 7 : ℕ) : ℝ)) = 1 / ((m : ℝ) + 1) := by
    push_cast
    field_simp
  rw [he]
  gcongr
  calc C ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C ^ (1 : ℝ) := by
        apply rpow_le_rpow_of_exponent_le hC
        rw [div_le_one hk]
        exact_mod_cast (by omega : 1 ≤ 7 * m + 7)
    _ = C := rpow_one C

theorem discr_bound_of_divisors_and_repr : SeventhPrimaryOfDivisorAndThird := by
  intro hD hRepr2 K hK m W hΔ hMin2
  set D := W.Δ.natAbs with hDDef
  have hD0 : D ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [prod_factorization_add_one_eq_card D hD0]
  set N : ℝ := (curveWeightedRadical W : ℝ) with hNSpec
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set G : ℝ := (sizeConstant2 K 0 : ℝ) with hGEq2
  have hG : 1 ≤ G := by
    simp only [hGEq2, sizeConstant2]
    have : 1 ≤ 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex2 0)) 1 ^ 7 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hSizeAux5 := hRepr2 K hK 0 W hΔ hMin2
  have h7 : (6 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = 7 := by norm_num
  rw [h7] at hSizeAux5
  have hDBound2 : (D : ℝ) ≤ G * N ^ (7 : ℝ) := by
    refine le_trans ?_ hSizeAux5
    have habs : (D : ℝ) = ((|W.Δ| : ℤ) : ℝ) := by
      rw [hDDef, Nat.cast_natAbs]
    rw [habs]
    exact_mod_cast le_max_right _ _
  have hcard := hD (7 * m + 7) D (by omega)
  have hRoot5 : (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ G * N ^ (1 / ((m : ℝ) + 1)) :=
    le_trans (rpow_le_rpow (Nat.cast_nonneg _) hDBound2 (by positivity))
      (seventh_power_rpow_rescale hG hN m)
  have hconst : (divisorCountConstant K m : ℝ) =
      ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * G := by
    simp only [divisorCountConstant, hGEq2]
    rw [show 14 * m + 14 = 2 * (7 * m + 7) by ring]
    push_cast
    ring
  rw [hconst, mul_assoc]
  calc (D.divisors.card : ℝ)
      ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) :=
        hcard
    _ ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (G * N ^ (1 / ((m : ℝ) + 1))) := by
        gcongr

end ArithmeticResults
