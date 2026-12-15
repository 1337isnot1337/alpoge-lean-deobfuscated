/- Reading edition
Proves a theta frame height comparison at level M with exponent lowered by 1/e, given a
level hypothesis and 4 ∣ M, and shows the grading and comparison constants are computable.
-/

import P.Periods.B.BoundedThetaNullAndFrameCoordinates
import P.AdditionalResults.W.WeightedBaseFibreHeightComparison
import P.AdditionalResults.P.PairedProjectModuleImports

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants Height Module

variable {g M : ℕ}

theorem theta_frame_bound_of_level {e : ℕ} (he : e ≠ 0) (hL : heightBoundConstant2 g e ≤ M) (h₄ : 4 ∣ M) :
    HeightLowerBound2 g M (thetaFrameExponent g - 1 / e) fun d => thetaFrameHeightComparison g M e * d := by
  have hpos : 0 < thetaFrameLevelThreshold g := by
    unfold thetaFrameLevelThreshold reductionConstant
    positivity
  have hlt : 512 * 4 ^ g * e * triangularNumberSucc g * g ^ 2 * (g + 1).factorial < M := by
    unfold heightBoundConstant2 at hL
    omega
  have hM : M ≠ 0 := by omega
  obtain ⟨S, _, X, hA, decay, hCover, s, n, hX⟩ := exists_bounded_theta_frame_system (g := g) (M := M)
    ((Nat.le_add_right _ _).trans hL) (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro Ω omegaField L L' _ _ _ _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := exists_nonvanishing_quarter_cover theta_first_jet_translation_law exists_nonzero_theta_level_two hM h₄ omegaField
  obtain ⟨ξ, hξ, h₀, h₁, h₂⟩ := hX Ω omegaField
  have hD : 0 < thetaFrameExponent g := by
    unfold thetaFrameExponent
    omega
  have hle : 4 ^ g ≤ 4 * thetaFrameExponent g * (4 ^ g * e) :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have card : Fintype.card (LayeredIndex (Fin g) 2) + (4 * thetaFrameExponent g * (4 ^ g * e) - 4 ^ g) =
      4 * thetaFrameExponent g * (4 ^ g * e) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have hIneq : ((4 ^ g * e : ℕ) : ℝ) * (16 * Real.pi * triangularNumberSucc g * g ^ 2 / M ^ 2) <
      Real.pi / (32 * (g + 1).factorial) := by
    have a : ((512 * 4 ^ g * e * triangularNumberSucc g * g ^ 2 * (g + 1).factorial : ℕ) : ℝ) < (M : ℝ) ^ 2 := by
      exact_mod_cast hlt.trans_le (Nat.le_self_pow two_ne_zero M)
    have b := mul_lt_mul_of_pos_left a Real.pi_pos
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast at b ⊢
    linarith
  have h := X.logHeight_le_of_integral_bounded hA (decay χ hχ) hCover hIneq card L' i _ 1 (w ^ 4) s ξ hξ κ 1 (n * κ' ^ 4) (h₀.trans hy)
    (h₁.trans (funext fun _ => by simp)) (h₂.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, theta_constant_eq_phase_mul_char omegaField.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have m : (0 : ℝ) < finrank L L' := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by rw [← finrank_mul_finrank ℚ L L', Nat.cast_mul]
  have k : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := by
    have := Computable2.NormBound2.logHeight_div_finrank_map (algebraMap L L') y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  rw [logHeight_pow, k, f, Nat.cast_sub hle] at h
  beta_reduce
  rw [relativeLogHeight3, div_add' _ _ _ m.ne', le_div_iff₀ m, thetaFrameHeightComparison]
  generalize logHeightComparisonConstant (combinedSystemBound (fourierCoefficientBound g M) (4 * thetaFrameExponent g) 0 (4 ^ g * e)) = c at h ⊢
  push_cast at h
  have e₁ : (1 : ℝ) ≤ e := Nat.one_le_cast.2 (Nat.pos_of_ne_zero he)
  have e₂ : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  generalize (4 : ℝ) ^ g = E at h e₂
  have p := mul_nonneg (zero_le_one.trans e₂) (mul_nonneg m.le (logHeight_nonneg y))
  have q : (1 : ℝ) ≤ 4 * (E * e) := by nlinarith
  have r := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (mul_pos d m).le) q
  have u : (e : ℝ) * (1 / e) = 1 := mul_one_div_cancel (by positivity)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have v : 4 * (E * e) * ((thetaFrameExponent g - 1 / e) * logHeight y * finrank L L') =
      (4 * thetaFrameExponent g * (E * e) - 4 * E * (e * (1 / e))) * (finrank L L' * logHeight y) := by ring
  rw [v, u]
  linarith

private theorem computable_symmetric_dim_succ : Computable triangularNumberSucc := by
  unfold triangularNumberSucc
  fun_prop

theorem computable_coord_grading : Computable₂ heightBoundConstant2 := by
  have h : ∀ g e R : ℕ × ℕ → ℕ, Computable g → Computable e → Computable R → (∀ p, triangularNumberSucc (g p) = R p) →
      Computable fun p => heightBoundConstant2 (g p) (e p) := fun g e R _ _ _ hR => by
    simp only [heightBoundConstant2, thetaFrameLevelThreshold, reductionConstant, hR]
    repeat' with_reducible first
      | assumption | exact Computable2.tailComplementSum.const _ | apply Computable2.tailComplementSum.add | apply Computable2.tailComplementSum.mul | apply Computable2.tailComplementSum.pow | apply Computable2.tailComplementSum.factorial2
  exact h _ _ _ .fst .snd (computable_symmetric_dim_succ.comp .fst) fun _ => rfl

theorem computable_frame_height_comparison2 : Computable fun x : ℕ × ℕ × ℕ => thetaFrameHeightComparison x.1 x.2.1 x.2.2 := by
  have h₁ : ∀ g M R : ℕ × ℕ × ℕ → ℕ, Computable g → Computable M → Computable R → (∀ p, triangularNumberSucc (g p) = R p) →
      Computable fun p => fourierCoefficientBound (g p) (M p) := fun g M R _ _ _ hR => by
    simp only [fourierCoefficientBound, hR]
    repeat' with_reducible first
      | assumption | exact Computable2.tailComplementSum.const _ | apply Computable2.tailComplementSum.add | apply Computable2.tailComplementSum.mul | apply Computable2.tailComplementSum.pow | apply Computable2.tailComplementSum.factorial2
  have h₂ : ∀ A k g e : ℕ × ℕ × ℕ → ℕ, Computable A → Computable k → Computable g → Computable e →
      Computable fun p => combinedSystemBound (A p) (4 * k p) 0 (4 ^ g p * e p) := fun A k g e _ _ _ _ => by
    unfold combinedSystemBound
    repeat' with_reducible first
      | assumption | exact Computable2.tailComplementSum.const _ | apply Computable2.tailComplementSum.add | apply Computable2.tailComplementSum.mul | apply Computable2.tailComplementSum.pow
  have h₃ : Computable thetaFrameExponent := by
    unfold thetaFrameExponent
    fun_prop
  have h₄ := h₂ _ _ _ _
    (h₁ _ _ _ .fst (Computable.fst.comp .snd) (computable_symmetric_dim_succ.comp .fst) fun _ => rfl) (h₃.comp .fst) .fst
    (Computable.snd.comp .snd)
  exact (computable_log_height_comparison.comp h₄).of_eq fun _ => rfl

end PeriodLatticeRealization
