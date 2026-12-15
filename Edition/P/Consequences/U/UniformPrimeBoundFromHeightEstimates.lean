/- Reading edition
Combines reduction, discriminant, height, and Cartan image estimates with uniform degree
bounds to derive the conditional bound 1000B(60d²) + A(d)⁶⁰⁰.
-/

module
public import P.Consequences.L.LargeCartanPrimeContradiction

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData ArithmeticResults NumberField Real Module

theorem uniform_prime_bound_of_estimates : uniformityAssembly := by
  intro hWeightStep hDiscr hRadical hInvariant hBetaPowLe hInvariants hNLe A B hMono hA hB F _ _ W p hΔ hcSpec hp hlt
  by_contra hPowLe
  have hlt' : 1000 * B (60 * finrank ℚ F ^ 2) + A (finrank ℚ F) ^ 600 < p := hlt
  have hFinrankPos : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hFinrankPow : finrank ℚ F ≤ finrank ℚ F ^ 7 := Nat.le_self_pow (by norm_num) _
  have hA1 := (hA (finrank ℚ F)).1
  have hTwoLt : 2 * finrank ℚ F < A (finrank ℚ F) := by
    have : 10 ^ 30 * finrank ℚ F ≤ 10 ^ 30 * finrank ℚ F ^ 7 := Nat.mul_le_mul_left _ hFinrankPow
    omega
  have hAPow : A (finrank ℚ F) ≤ A (finrank ℚ F) ^ 600 :=
    le_self_pow₀ (by omega) (by norm_num)
  have h5 : 5 ≤ p := by
    have : 10 ^ 30 * 1 ≤ 10 ^ 30 * finrank ℚ F ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hFinrankPos)
    omega
  obtain ⟨K, _, _, V, hK, hVSpec⟩ :=
    hWeightStep B hB F W p hΔ hcSpec hp h5 (by omega) (by omega) hPowLe
  exact false_of_large_cartan_prime hRadical hDiscr hInvariant hBetaPowLe hInvariants hNLe hMono hA hB V p (finrank ℚ F)
    hVSpec hp hK hlt'

end ArithmeticResults.DegreeTheory
