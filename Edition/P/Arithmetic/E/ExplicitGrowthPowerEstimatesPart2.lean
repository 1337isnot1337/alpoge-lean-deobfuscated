/- Reading edition
Develops arithmetic rules for bounds by powers of X and applies them to the logarithmic
radius, auxiliary height, and amplified growth.
-/

import P.PrimeSelection.P.PrimeSelectionGrowthReductionsPart3

namespace ArithmeticCore.EffectiveMordell3
open PrimeBounds

structure ImportedBelow (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace ImportedBelow
variable {X e e' a b : ℕ}

theorem mono (hX : 2 ≤ X) (h : ImportedBelow X e a) (he : e ≤ e') : ImportedBelow X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩
theorem of_le2 (h : ImportedBelow X e a) (hb : b ≤ a) : ImportedBelow X e b := ⟨hb.trans h.le⟩
theorem mul (h : ImportedBelow X e a) (h' : ImportedBelow X e' b) : ImportedBelow X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩
theorem pow (h : ImportedBelow X e a) (b : ℕ) : ImportedBelow X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩
theorem add (hX : 2 ≤ X) (h : ImportedBelow X e a) (h' : ImportedBelow X e b) : ImportedBelow X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩
theorem succ_of_scale_by_q (hX : 2 ≤ X) (h : ImportedBelow X e a) : ImportedBelow X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : ImportedBelow X e a := ⟨h.trans (Nat.pow_le_pow_left hX e)⟩
end ImportedBelow

variable {X d : ℕ}

theorem imported_below_two_pow_log_radius_sq (hd : 1 ≤ d) (hX : 30 * d ≤ X) : ImportedBelow X 22 (2 ^ logRadius (50 * d * 2) ^ 2) := by
  have hThirtyLeX : 30 ≤ X := by omega
  have h₁ : logRadius (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold logRadius
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : ImportedBelow X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (ImportedBelow.const (a := 2 ^ 26) hThirtyLeX 6 (by norm_num))).of_le2 ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

theorem imported_below_auxiliary_height (hd : 1 ≤ d) (hX : 30 * d ≤ X) {E : ℕ} (hE : ImportedBelow X 4608 E) :
    ImportedBelow X (1860000 * d) (auxiliaryHeight (50 * d) 2 E) := by
  have hThirtyLeX : 30 ≤ X := by omega
  have hc := imported_below_two_pow_log_radius_sq hd hX
  have hc' : ImportedBelow X 22 (logRadius (50 * d * 2) ^ 2) := hc.of_le2 Nat.lt_two_pow_self.le
  have hb : ImportedBelow X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold auxiliaryHeight
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((ImportedBelow.const (a := 4) hThirtyLeX 1 (by norm_num)).mul (hc.pow _)).mul
    (((((ImportedBelow.const (a := 128 * 2 ^ 3) hThirtyLeX 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

theorem amplified_growth_power_bound (hd : 1 ≤ d) (hX : 30 * d ≤ X) {k : ℕ} (hk : ImportedBelow X 288 (2 * k + 2)) :
    ImportedBelow X (3100000000000000 * d) (amplifiedGrowth (scaledGrowth explicitGrowth) (10 * d) 1 2 k) := by
  have hThirtyLeX : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : ImportedBelow X (527040 * d) (AbcCriteria.amplificationFactor (10 * d) 1 2 k) := (hk.pow _).mono h2 (by omega)
  have hE : ImportedBelow X 4608 (inputScale 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := imported_below_auxiliary_height hd hX hE
  have ho : E.PrimeLifting.levelParameter2 2 * 530 = 1198860 := by
    unfold E.PrimeLifting.levelParameter2 E.hWMeasurable
    norm_num
  unfold amplifiedGrowth scaledGrowth explicitGrowth
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize AbcCriteria.amplificationFactor (10 * d) 1 2 k = R at hR ⊢
  generalize auxiliaryHeight (50 * d) 2 (inputScale 1 k) = D at hD ⊢
  have hm := (hR.succ_of_scale_by_q h2).mul (hD.pow 2)
  refine (((((((ImportedBelow.const (a := 100) hThirtyLeX 2 (by norm_num)).mul (hm.pow 3)).pow 200).mul
    ((ImportedBelow.const (a := 3) hThirtyLeX 1 (by norm_num)).pow _)).pow _).succ_of_scale_by_q h2).mul hR).mono h2 ?_
  omega

end ArithmeticCore.EffectiveMordell3
