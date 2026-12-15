/- Reading edition
Combines an intermediate height estimate with a small case hypothesis and a lifting
condition to derive the exceptional height inequality for specialized polynomial
evaluations.
-/

import P.Arithmetic.I.ImportedHeightTransferBasics

namespace ArithmeticCore.HeightTransfer2

open MvPolynomial NumberField Height Module V.Vojta

theorem exceptional_height_bound_of_cases : ExceptionalHeightAssembly := by
  intro G G' hL hGG small g M r N m k B e p X q hd hX hm ne hq sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_growth_iterate i g
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_growth g
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * (g + 1) := ⟨_, rfl⟩
  have j₂ : j ≤ G^[2] g := hj ▸ hG.val_prod_le_add (le_trans (by omega) two) (le_trans (by omega) two)
  have hjG : j * g ≤ G^[3] g := hG.val_prod_le_add j₂ (up 2)
  have hw : m * j + k * j ≤ G^[3] g := le_trans (by nlinarith) hjG
  have hd' := hd.pow j (up 3) hjG
  obtain ⟨L, q', L₀, L₁, hq', hs, hL1Spec⟩ := small (G^[3] g) M r N (m * j) (k * j) B e _ X (q ^ j) hd' (hX.mono (up 3)) hw ne
    (pow_ne_zero j hq) fun i => by simpa only [map_pow, mul_pow] using (sec i).pow j
  have four : G (G^[3] g) ≤ G^[4] g := hG.growth_le_step le_rfl
  have L₄ := L₁.trans four
  have succ : G^[3] g + 1 ≤ G^[4] g := (hG.lowerTail _).trans_le four
  have key := hGG (G^[5] g) M r N _ _ B e _ X q' (hd'.pow L (hG.up le_rfl (by norm_num))
    (hG.val_prod_le_add L₄ (hG.up le_rfl (by norm_num)))) (hX.mono (up 5))
    (show m * j * L + (k * j + 1) * L ≤ _ from le_trans (by nlinarith) (hG.val_prod_le_add succ L₄)) ne hq'
    (alg_of_size_mono2 (hG.up four (by norm_num)) hs) (fun i => by simpa only [map_pow] using hL1Spec i) F y hy
  set d := finrank ℚ F
  have hb : G (G^[5] g + d) ≤ G' (g + d) := hL.le (hG.growth_le_step (hG.val_add_le
    (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 5 _)))) (by norm_num)
  refine key.imp (exceptional_mono hb) fun h => ?_
  rw [logHeight_eval_pow, logHeight_eval_pow] at h
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L₀
  have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
  have hjEq : (j : ℝ) * (1 / (g + 1)) = 2 := by
    rw [hj]
    push_cast
    field_simp
  have hb' : (G (G^[5] g + d) : ℝ) ≤ L * (j * G' (g + d)) := (Nat.cast_le.2 hb).trans
    ((le_mul_of_one_le_left (by positivity) hj₁).trans (le_mul_of_one_le_left (by positivity) hL₁))
  have ht := mul_le_mul_of_nonneg_right hL₁ (logHeight_nonneg y)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le hL₁)) (one_pos.trans_le hj₁)
  have : (L : ℝ) * (j * ((k + 1 / (g + 1)) * logHeight y)) = (k * j + 2) * L * logHeight y := by
    rw [← hjEq]
    ring
  push_cast
  nlinarith

end ArithmeticCore.HeightTransfer2
