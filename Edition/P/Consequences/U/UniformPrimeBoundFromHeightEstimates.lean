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
  intro hWeightStep hDiscr3 hRadical5 hInvariant hBetaPowLe2 hInvariants hNLe2 A B hMono11 hA hB F _ _ W p hΔ hcSpec2 hp hlt
  by_contra hPowLe
  have hlt' : 1000 * B (60 * finrank ℚ F ^ 2) + A (finrank ℚ F) ^ 600 < p := hlt
  have hBasicBound : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hdEstimate : finrank ℚ F ≤ finrank ℚ F ^ 7 := Nat.le_self_pow (by norm_num) _
  have hAConditions := (hA (finrank ℚ F)).1
  have hdBound : 2 * finrank ℚ F < A (finrank ℚ F) := by
    have : 10 ^ 30 * finrank ℚ F ≤ 10 ^ 30 * finrank ℚ F ^ 7 := Nat.mul_le_mul_left _ hdEstimate
    omega
  have hPowActMem : A (finrank ℚ F) ≤ A (finrank ℚ F) ^ 600 :=
    le_self_pow₀ (by omega) (by norm_num)
  have h5 : 5 ≤ p := by
    have : 10 ^ 30 * 1 ≤ 10 ^ 30 * finrank ℚ F ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hBasicBound)
    omega
  obtain ⟨K, _, _, V, hK, hReductionBound⟩ :=
    hWeightStep B hB F W p hΔ hcSpec2 hp h5 (by omega) (by omega) hPowLe
  exact false_of_large_cartan_prime hRadical5 hDiscr3 hInvariant hBetaPowLe2 hInvariants hNLe2 hMono11 hA hB V p (finrank ℚ F)
    hReductionBound hp hK hlt'

end ArithmeticResults.DegreeTheory
