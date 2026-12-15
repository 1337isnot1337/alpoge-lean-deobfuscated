/- Reading edition
Bounds powers of tower-dominated quantities and shows 2 raised to a level index is at most
(j + 2) to a first-level tower power. This yields the level growth bound.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Arithmetic.T.TowerParameterArithmetic

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly ArithmeticCore.EffectiveTranscendence.TowerBounds4 TowerParameterBounds

namespace LevelGrowthBound

variable {P a k : ℕ}

theorem pow_le_pow_tower_one (hP : 1 ≤ P) {y t : ℕ} (ha : a ≤ P ^ expTower 1 y) (hk : k ≤ expTower 1 t) :
    a ^ k ≤ P ^ expTower 1 (y + t) :=
  (pow_le_pow_mul ha k).trans (Nat.pow_le_pow_right hP ((Nat.mul_le_mul_left _ hk).trans_eq (pow_add 2 y t).symm))

theorem endpointCutWeight_bounds (g : ℕ) : 10 ^ 15 ≤ endpointCutWeight g 5 ∧ g + 1 ≤ endpointCutWeight g 5 ∧ endpointCutWeight g 3 ≤ endpointCutWeight g 5 ∧ endpointCutWeight g 4 ≤ endpointCutWeight g 5 := by
  unfold endpointCutWeight
  refine ⟨?_, le_trans (by omega) (Nat.le_self_pow (by norm_num) _), Nat.pow_le_pow_right (by omega) (by norm_num),
    Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  calc 10 ^ 15 = 1000 ^ 5 := by norm_num
    _ ≤ (1000 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5

theorem two_pow_level_le_tower_one (g j : ℕ) : 2 ^ logSizeBudget g j ≤ (j + 2) ^ expTower 1 (endpointCutWeight g 5 + 2) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have hPowLe : 2 ^ (Nat.log 2 (j + 1) + 1) ≤ (j + 2) ^ 2 := by
    rw [pow_succ]
    nlinarith
  rw [logSizeBudget, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ j + 2 by omega) _) hPowLe).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  change 2 ^ endpointCutWeight g 5 + 2 ≤ 2 ^ (endpointCutWeight g 5 + 2)
  have h1 := Nat.one_le_two_pow (n := endpointCutWeight g 5)
  have e : 2 ^ (endpointCutWeight g 5 + 2) = 2 ^ endpointCutWeight g 5 * 4 := by rw [pow_add]; norm_num
  omega

end LevelGrowthBound

open LevelGrowthBound in
theorem level_growth_bound : ExplicitTowerBounds.LevelGrowthBound := by
  intro hF g j
  obtain ⟨levelW, hg, h3, h4⟩ := endpointCutWeight_bounds g
  have hP : 2 ≤ j + 2 := by omega
  have hB := two_pow_level_le_tower_one g j
  have hG := (hF 0).2.1 9 (2 ^ logSizeBudget g j)
  have hE : (0 + 11) ^ (2 * 9) ≤ expTower 1 64 := by
    change _ ≤ 2 ^ 64
    norm_num
  have e2 : 2 * 10 ^ 15 * (g + 1) ^ 5 = 2 * endpointCutWeight g 5 := by
    unfold endpointCutWeight
    ring
  rw [auxiliaryBound5, atlasPlaceTowerBound, e2, powerDegreeBound]
  generalize 2 ^ logSizeBudget g j = B at hB hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (FourPointHypotheses.baseGrowth 0)^[9] B = F at hG ⊢
  generalize endpointCutWeight g 3 = offset24 at h3 ⊢
  generalize endpointCutWeight g 4 = exponent31 at h4 ⊢
  generalize endpointCutWeight g 5 = W at levelW hg h3 h4 hB ⊢
  have hT : ∀ {c : ℕ}, c ≤ W → c ≤ (j + 2) ^ expTower 1 W := fun h => le_pow_tower hP (le_tower_of_le h)
  have hTwoLeW : 2 ≤ W := by linarith
  have h1 : 0 + B + 2 ≤ (j + 2) ^ expTower 1 (W + 3) := by
    rw [Nat.zero_add]
    exact add_le_pow_tower_succ (h := 0) hP hB (hT hTwoLeW) (by omega) (by omega)
  have h2 : F ≤ (j + 2) ^ expTower 1 (W + 3 + 64) := hG.trans (pow_le_pow_tower_one (by omega) h1 hE)
  have hBFLe : B * F ≤ (j + 2) ^ expTower 1 (W + 68) := mul_le_pow_tower_succ (h := 0) hP hB h2 (by omega) (by omega)
  have hOneBFLe : 1 + B * F ≤ (j + 2) ^ expTower 1 (W + 69) :=
    add_le_pow_tower_succ (h := 0) hP (hT (by omega)) hBFLe (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (j + 2) ^ expTower 1 (W + 70) := mul_le_pow_tower_succ (h := 0) hP hB hOneBFLe (by omega) (by omega)
  have hGBLe : g + B * (1 + B * F) ≤ (j + 2) ^ expTower 1 (W + 71) :=
    add_le_pow_tower_succ (h := 0) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (j + 2) ^ expTower 1 (W + 72) :=
    add_le_pow_tower_succ (h := 0) hP hGBLe (hT (by omega)) (by omega) (by omega)
  have hPowFiveLe : (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ expTower 1 (W + 72 + 3) :=
    pow_le_pow_tower_one (by omega) h7 (by change 5 ≤ 2 ^ 3; norm_num)
  have hA : 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ expTower 1 (W + 76) :=
    mul_le_pow_tower_succ (h := 0) hP (hT levelW) hPowFiveLe (by omega) (by omega)
  generalize 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 = A at hA ⊢
  have hTwoPowLe : 2 ^ exponent31 ≤ (j + 2) ^ expTower 1 W := two_pow_le_pow_tower hP (le_tower_of_le h4)
  have hM : offset24 + 2 ^ exponent31 + 1 + 1 ≤ (j + 2) ^ expTower 1 (W + 3) :=
    add_le_pow_tower_succ (h := 0) (z := W + 3) hP
      (add_le_pow_tower_succ (h := 0) (z := W + 2) hP (add_le_pow_tower_succ (h := 0) (z := W + 1) hP (hT h3) hTwoPowLe
        (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)
  have hs : A + (offset24 + 2 ^ exponent31 + 1 + 1) + 1 ≤ (j + 2) ^ expTower 1 (W + 78) :=
    add_le_pow_tower_succ (h := 0) hP (add_le_pow_tower_succ (h := 0) (z := W + 77) hP hA hM (by omega) (by omega))
      (hT (by omega)) (by omega) (by omega)
  have hTowerLe : expTower 1 (W + 78) ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (n := 2) (by norm_num) (show W + 78 ≤ 2 * W by linarith)
  have hTowerEq : expTower 4 exponent31 = expTower 3 (2 ^ exponent31) := (tower_tower_eq_tower_add 1 exponent31 3).symm
  calc expTower 3 A + (expTower 3 offset24 + expTower 4 exponent31 + 1) ≤ expTower 3 A + expTower 3 (offset24 + 2 ^ exponent31 + 1 + 1) := by
        rw [hTowerEq]
        exact Nat.add_le_add_left (succ_le_tower_of_succ_le (tower_add_le 2 offset24 (2 ^ exponent31)) le_rfl) _
    _ ≤ expTower 3 (A + (offset24 + 2 ^ exponent31 + 1 + 1) + 1) := tower_add_le 2 _ _
    _ ≤ _ := tower_mono 3 (hs.trans (Nat.pow_le_pow_right (by omega) hTowerLe))

end ArithmeticCore.ExplicitTowerBounds
