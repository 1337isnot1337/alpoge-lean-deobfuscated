/- Reading edition
Defines auxiliary growth functions for effective box estimates and proves that the initial
iterated power bound dominates its input.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2

namespace Vojta

def shiftedPowerTower (m : ℕ) : ℕ := (m + 2) ^ ((m + 2) ^ (m + 2))

theorem le_shifted_power_tower (m : ℕ) : m ≤ shiftedPowerTower m :=
  calc m ≤ m + 2 := by omega
    _ ≤ (m + 2) ^ ((m + 2) ^ (m + 2)) := Nat.le_self_pow (pow_pos (by omega) _).ne' _

def tripleGrowthOfTower (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (G (shiftedPowerTower m)))

def boxParameterBound (G : ℕ → ℕ) (m : ℕ) : ℕ := 8 * (m + 1) ^ 3 * (tripleGrowthOfTower G m + 1)

def boxEstimateBound (G : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (m d : ℕ) : ℕ :=
  4 * (m + 1) ^ 3 * (tripleGrowthOfTower G m + 1) * (C (boxParameterBound G m) d + (tripleGrowthOfTower G m + m + 2) ^ 2 * (d + 1))

def squareOfSizeAddTwo (g : ℕ) : ℕ := (g + 2) ^ 2

def combinedBoxGrowthBound (G : ℕ → ℕ) (m : ℕ) : ℕ := G (boxParameterBound G m) + G (max (shiftedPowerTower m) (G (shiftedPowerTower m)))

end Vojta

end ArithmeticResults.GeneratedCotangent2
