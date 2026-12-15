/- Reading edition
Combines Gaussian error estimates with finite differences and maximal minor extraction to
establish the theta frame bound under the prescribed level and reduction hypotheses.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfacesPart2
public import P.AbelianHeights.T.ThetaNullFourierInversion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex ArithmeticCore.AbelianHeights2.ThetaConstantFourierInversion

variable {g : ℕ}

private theorem bilinear_bound_of_row_bounds {c : ℝ} (hc : 0 < c) (Z : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ)
    (hDataZ : ∀ i l, c * |Z i l| ≤ d i) (m k : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    c * |intToReal m ⬝ᵥ Z *ᵥ intToReal k| ≤ g * ∑ i, |(m i : ℝ)| * d i := by
  have inner : ∀ i, c * |∑ l, Z i l * (k l : ℝ)| ≤ g * d i := by
    intro i
    calc c * |∑ l, Z i l * (k l : ℝ)| ≤ c * ∑ l, |Z i l * (k l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
      _ = ∑ l, c * |Z i l| * |(k l : ℝ)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [abs_mul]; ring
      _ ≤ ∑ _l : Fin g, d i := Finset.sum_le_sum fun l _ =>
          (mul_le_of_le_one_right (by positivity) (hk l)).trans (hDataZ i l)
      _ = g * d i := by simp
  simp only [dotProduct, mulVec, intToReal]
  calc c * |∑ i, (m i : ℝ) * ∑ l, Z i l * (k l : ℝ)|
      ≤ c * ∑ i, |(m i : ℝ) * ∑ l, Z i l * (k l : ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
    _ = ∑ i, |(m i : ℝ)| * (c * |∑ l, Z i l * (k l : ℝ)|) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [abs_mul]; ring
    _ ≤ ∑ i, |(m i : ℝ)| * (g * d i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inner i) (abs_nonneg _)
    _ = g * ∑ i, |(m i : ℝ)| * d i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem quadratic_gap_of_level_shift {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : isMinkowskiReduced c τ) {M : ℕ} (hMCast2 : 4 * g ≤ M * c ^ 2) (m k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    M ^ 2 * c ^ 2 * latticeSqNorm m / 2 ≤ intToReal (k + (M : ℤ) • m) ⬝ᵥ τ.map Complex.im *ᵥ
      intToReal (k + (M : ℤ) • m) - intToReal k ⬝ᵥ τ.map Complex.im *ᵥ intToReal k := by
  set Y := τ.map Complex.im with hY
  have hShiftCast : intToReal (k + (M : ℤ) • m) = intToReal k + (M : ℝ) • intToReal m := by
    funext j; simp [intToReal]
  have hQuadDiff : intToReal (k + (M : ℤ) • m) ⬝ᵥ Y *ᵥ intToReal (k + (M : ℤ) • m) - intToReal k ⬝ᵥ Y *ᵥ intToReal k =
      M * (intToReal m ⬝ᵥ Yᵀ *ᵥ intToReal k) + M * (intToReal m ⬝ᵥ Y *ᵥ intToReal k) +
        M ^ 2 * (intToReal m ⬝ᵥ Y *ᵥ intToReal m) := by
    have hX1 : intToReal k ⬝ᵥ Y *ᵥ intToReal m = intToReal m ⬝ᵥ Yᵀ *ᵥ intToReal k := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    rw [hShiftCast]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hX1]
    ring
  have hDiagImNonneg : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (h.1 i)
  have hb1 := bilinear_bound_of_row_bounds hc Yᵀ (fun i => (τ i i).im)
    (fun i l => by simpa [hY, abs_sub_comm] using (h.2.1 l i).trans (min_le_right _ _)) m k hk
  have hb2 := bilinear_bound_of_row_bounds hc Y (fun i => (τ i i).im)
    (fun i l => by simpa [hY] using (h.2.1 i l).trans (min_le_left _ _)) m k hk
  set T := ∑ i, (τ i i).im * intToReal m i ^ 2 with hT
  have hT' : ∑ i, |(m i : ℝ)| * (τ i i).im ≤ T := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : |(m i : ℝ)| ≤ intToReal m i ^ 2 := by
      simp only [intToReal]
      rcases eq_or_ne (m i) 0 with h0 | h0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        rw [← sq_abs]; nlinarith
    nlinarith [hDiagImNonneg i]
  have hQ : c * T ≤ intToReal m ⬝ᵥ Y *ᵥ intToReal m := h.2.2.1 (intToReal m)
  have hTS : c * latticeSqNorm m ≤ T := by
    rw [hT, latticeSqNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [intToReal]
    nlinarith [h.1 i, sq_nonneg (m i : ℝ)]
  have hTNonneg : 0 ≤ T := le_trans (mul_nonneg hc.le (latticeSqNorm_nonneg m)) hTS
  rw [hQuadDiff]
  have hMPos10 : (0 : ℝ) ≤ M := M.cast_nonneg
  have e1 := abs_le.1 (show |intToReal m ⬝ᵥ Yᵀ *ᵥ intToReal k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb1.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have e2 := abs_le.1 (show |intToReal m ⬝ᵥ Y *ᵥ intToReal k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb2.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have key : M ^ 2 * c ^ 3 * latticeSqNorm m / 2 ≤ c * (M * (intToReal m ⬝ᵥ Yᵀ *ᵥ intToReal k) +
      M * (intToReal m ⬝ᵥ Y *ᵥ intToReal k) + M ^ 2 * (intToReal m ⬝ᵥ Y *ᵥ intToReal m)) := by
    have f1 : c * (M * (intToReal m ⬝ᵥ Yᵀ *ᵥ intToReal k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e1.1 (mul_nonneg hc.le hMPos10)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have f2 : c * (M * (intToReal m ⬝ᵥ Y *ᵥ intToReal k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e2.1 (mul_nonneg hc.le hMPos10)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have hScaledQuadLower : c * (M ^ 2 * (intToReal m ⬝ᵥ Y *ᵥ intToReal m)) ≥ M ^ 2 * c * (c * T) := by
      have := mul_le_mul_of_nonneg_left hQ (mul_nonneg hc.le (sq_nonneg (M : ℝ)))
      linarith
    have hCrossTermLe : 2 * (M * g * T) ≤ M ^ 2 * c ^ 2 * T / 2 := by
      have := mul_le_mul_of_nonneg_right hMCast2 (mul_nonneg hMPos10 hTNonneg)
      nlinarith
    have hScaledCubicLe : M ^ 2 * c ^ 3 * latticeSqNorm m ≤ M ^ 2 * c ^ 2 * T := by
      have := mul_le_mul_of_nonneg_left hTS (mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg c))
      nlinarith
    nlinarith
  rw [show M ^ 2 * c ^ 3 * latticeSqNorm m / 2 = c * (M ^ 2 * c ^ 2 * latticeSqNorm m / 2) by ring] at key
  exact le_of_mul_le_mul_left key hc

private theorem scaled_gaussian_moment_bound {a : ℝ} (ha : 0 < a) {M S : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S) :
    M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S))) ≤
      2 * Real.exp a / (a ^ 2 * M ^ 2) * (S * Real.exp (-(a * S))) := by
  have h1 : Real.exp (-(a * (M ^ 2 * S))) ≤
      Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ (M ^ 2 - 1) * (S - 1) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  have h2 : M ^ 2 * Real.exp (-(a * M ^ 2)) ≤ 2 / (a ^ 2 * M ^ 2) := by
    have hf := Real.pow_div_factorial_le_exp (a * M ^ 2) (by positivity) 2
    norm_num at hf
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hS0 : 0 ≤ S * Real.exp (-(a * S)) := by positivity
  calc M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S)))
      ≤ M ^ 2 * S * (Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp a * (M ^ 2 * Real.exp (-(a * M ^ 2))) * (S * Real.exp (-(a * S))) := by ring
    _ ≤ Real.exp a * (2 / (a ^ 2 * M ^ 2)) * (S * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hS0
    _ = _ := by ring

private theorem injective_add_int_smul {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) :
    Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
  intro m m' hm
  funext j
  have := congrFun hm j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
  exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this

private theorem one_le_normSq_of_ne_zero {m : Fin g → ℤ} (hm : m ≠ 0) : 1 ≤ latticeSqNorm m := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(m j : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have := sq_le_latticeSqNorm m j
  rw [← sq_abs] at this
  nlinarith

private theorem normSq_level_shift_le {M : ℕ} (k m : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    latticeSqNorm (k + (M : ℤ) • m) ≤ 2 * g + 2 * M ^ 2 * latticeSqNorm m := by
  have h : ∀ j, (((k + (M : ℤ) • m) j : ℤ) : ℝ) ^ 2 ≤ 2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2 := by
    intro j
    have hKCoordSqLeOne : ((k j : ℝ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hk j, abs_nonneg (k j : ℝ)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    nlinarith [sq_nonneg ((k j : ℝ) - M * m j)]
  calc latticeSqNorm (k + (M : ℤ) • m) ≤ ∑ j : Fin g, (2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun j _ => h j
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, latticeSqNorm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem summable_weighted_theta_terms {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : isMinkowskiReduced c τ) (C : ℂ) (t : Option (SymmetricIndex g)) :
    Summable fun n => monomialWeight4 t n * (thetaNullTerm τ n * C) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded
    (((summable_pow_mul_gaussian 0 ha).add (summable_pow_mul_gaussian 1 ha)).mul_right ‖C‖) fun n => ?_
  have hg : ‖thetaNullTerm τ n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * latticeSqNorm n)) := by
    simpa [norm_fourier_character3] using norm_theta_term_mul_character_le hc h (M := 1) 0 n
  rw [norm_mul, norm_mul]
  calc ‖monomialWeight4 t n‖ * (‖thetaNullTerm τ n‖ * ‖C‖)
      ≤ (1 + latticeSqNorm n) * (Real.exp (-(Real.pi * c ^ 2 * latticeSqNorm n)) * ‖C‖) :=
        mul_le_mul (norm_monomialWeight_le t n) (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
          (by positivity) (by linarith [latticeSqNorm_nonneg n])
    _ = _ := by ring

private theorem normalized_coset_sum_error_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : isMinkowskiReduced c τ) {M : ℕ} (hM1 : 1 ≤ M) (hMCast2 : 4 * g ≤ M * c ^ 2) (k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) (t : Option (SymmetricIndex g)) :
    ‖residueClassThetaSum M τ k t - monomialWeight4 t k‖ ≤ (2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) /
      ((Real.pi * c ^ 2 / 2) ^ 2 * M ^ 2)) *
        ∑' m : Fin g → ℤ, latticeSqNorm m ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * latticeSqNorm m)) := by
  set a := Real.pi * c ^ 2 / 2 with haDef
  have ha : 0 < a := by positivity
  set C : ℂ := cexp (-(Real.pi * I * (intToComplex2 k ⬝ᵥ τ *ᵥ intToComplex2 k))) with hC
  have hsum : Summable fun m : Fin g → ℤ =>
      monomialWeight4 t (k + (M : ℤ) • m) * (thetaNullTerm τ (k + (M : ℤ) • m) * C) :=
    (summable_weighted_theta_terms hc h C t).comp_injective (injective_add_int_smul (M := M) (by omega) k)
  have hOneLeMReal : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  rw [residueClassThetaSum, ← hC, hsum.tsum_eq_add_tsum_ite 0]
  have h0 : thetaNullTerm τ k * C = 1 := by
    rw [thetaNullTerm, hC, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [smul_zero, add_zero, h0, mul_one, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((summable_pow_mul_gaussian 1 ha).hasSum.mul_left _) fun m => ?_
  split_ifs with hm
  · rw [norm_zero]
    have : 0 ≤ latticeSqNorm m ^ 1 * Real.exp (-(a * latticeSqNorm m)) := by
      have := latticeSqNorm_nonneg m; positivity
    positivity
  · have hS := one_le_normSq_of_ne_zero hm
    have hnorm : ‖thetaNullTerm τ (k + (M : ℤ) • m) * C‖ ≤ Real.exp (-(a * (M ^ 2 * latticeSqNorm m))) := by
      rw [norm_mul, norm_thetaNullTerm, hC, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
      have hNegQuadRe : (-(Real.pi * I * (intToComplex2 k ⬝ᵥ τ *ᵥ intToComplex2 k))).re =
          Real.pi * (intToReal k ⬝ᵥ τ.map Complex.im *ᵥ intToReal k) := by
        rw [← im_quadForm_int]; simp [Complex.mul_re]
      rw [hNegQuadRe]
      have := quadratic_gap_of_level_shift hc h hMCast2 m k hk
      rw [haDef]
      nlinarith [Real.pi_pos]
    have hShiftNormLe : ‖monomialWeight4 t (k + (M : ℤ) • m)‖ ≤ (2 * g + 3) * (M ^ 2 * latticeSqNorm m) := by
      have h1 := norm_monomialWeight_le t (k + (M : ℤ) • m)
      have h2 := normSq_level_shift_le (M := M) k m hk
      have h3 : 1 ≤ (M : ℝ) ^ 2 * latticeSqNorm m := by nlinarith
      have h4 : (0 : ℝ) ≤ g := g.cast_nonneg
      nlinarith
    rw [norm_mul]
    calc ‖monomialWeight4 t (k + (M : ℤ) • m)‖ * ‖thetaNullTerm τ (k + (M : ℤ) • m) * C‖
        ≤ (2 * g + 3) * (M ^ 2 * latticeSqNorm m) * Real.exp (-(a * (M ^ 2 * latticeSqNorm m))) :=
          mul_le_mul hShiftNormLe hnorm (norm_nonneg _) (by positivity)
      _ = (2 * g + 3) * ((M : ℝ) ^ 2 * latticeSqNorm m * Real.exp (-(a * (M ^ 2 * latticeSqNorm m)))) := by ring
      _ ≤ (2 * g + 3) *
            (2 * Real.exp a / (a ^ 2 * M ^ 2) * (latticeSqNorm m * Real.exp (-(a * latticeSqNorm m)))) :=
          mul_le_mul_of_nonneg_left (scaled_gaussian_moment_bound ha hOneLeMReal hS) (by positivity)
      _ = _ := by ring

private def secondDifference (F : (Fin g → ℤ) → ℂ) : Option (SymmetricIndex g) → ℂ
  | none => F 0
  | some p => if p.1.1 = p.1.2 then F (Pi.single p.1.1 1) - F 0 else
      F (Pi.single p.1.1 1 + Pi.single p.1.2 1) - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) +
        F 0

private theorem sum_quadraticFiniteDifference_mul {β : Type} [Fintype β] (w : (Fin g → ℤ) → β → ℂ) (R : β → ℂ)
    (s : Option (SymmetricIndex g)) :
    ∑ b, secondDifference (fun k => w k b) s * R b = secondDifference (fun k => ∑ b, w k b * R b) s := by
  cases s with
  | none => rfl
  | some p =>
    simp only [secondDifference]
    split_ifs
    · simp [sub_mul, Finset.sum_sub_distrib]
    · simp [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem abs_single_one_le_one (i l : Fin g) : |((Pi.single i 1 : Fin g → ℤ) l : ℝ)| ≤ 1 := by
  by_cases h : l = i
  · subst h; simp
  · simp [h]

private theorem quadraticFiniteDifference_error_le (F G : (Fin g → ℤ) → ℂ) {ε : ℝ}
    (hFG : ∀ k : Fin g → ℤ, (∀ l, |(k l : ℝ)| ≤ 1) → ‖F k - G k‖ ≤ ε)
    (s : Option (SymmetricIndex g)) : ‖secondDifference F s - secondDifference G s‖ ≤ 4 * ε := by
  have h0 := hFG 0 (fun l => by simp)
  have hε : 0 ≤ ε := (norm_nonneg _).trans h0
  cases s with
  | none => simp only [secondDifference]; linarith
  | some p =>
    have h1 := hFG _ (abs_single_one_le_one p.1.1)
    simp only [secondDifference]
    split_ifs with hp
    · calc ‖F (Pi.single p.1.1 1) - F 0 - (G (Pi.single p.1.1 1) - G 0)‖
          = ‖(F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) - (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε := (norm_sub_le _ _).trans (add_le_add h1 h0)
        _ ≤ 4 * ε := by linarith
    · have h2 := hFG _ (abs_single_one_le_one p.1.2)
      have h3 := hFG (Pi.single p.1.1 1 + Pi.single p.1.2 1) fun l => by
        by_cases hl : l = p.1.1
        · subst hl; simp [hp]
        · by_cases hl' : l = p.1.2
          · subst hl'; simp [hl]
          · simp [hl, hl']
      set x : Fin g → ℤ := Pi.single p.1.1 1 + Pi.single p.1.2 1
      calc ‖F x - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) + F 0 -
            (G x - G (Pi.single p.1.1 1) - G (Pi.single p.1.2 1) + G 0)‖
          = ‖(F x - G x) - (F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) -
              (F (Pi.single p.1.2 1) - G (Pi.single p.1.2 1)) + (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε + ε + ε := by
            refine (norm_add_le _ _).trans (add_le_add ?_ h0)
            refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
            exact (norm_sub_le _ _).trans (add_le_add h3 h1)
        _ = 4 * ε := by ring

private theorem quadraticFiniteDifference_monomial (s t : Option (SymmetricIndex g)) :
    secondDifference (fun k => monomialWeight4 t k) s = if s = t then 1 else 0 := by
  cases s with
  | none =>
    cases t with
    | none => simp [secondDifference, monomialWeight4]
    | some q => simp [secondDifference, monomialWeight4]
  | some p =>
    obtain ⟨⟨i, j⟩, hij⟩ := p
    cases t with
    | none =>
      simp only [secondDifference, monomialWeight4, Option.elim]
      split_ifs <;> simp_all
    | some q =>
      obtain ⟨⟨i', j'⟩, hij'⟩ := q
      simp only [secondDifference, monomialWeight4, Option.elim, Option.some.injEq, Subtype.mk.injEq,
        Prod.mk.injEq]
      by_cases h : i = j
      · subst h
        by_cases h1 : i' = i <;> by_cases h2 : j' = i <;>
          simp [h1, h2] <;> order
      · simp only [h, ite_false]
        have hlt : i < j := lt_of_le_of_ne hij h
        by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> by_cases h3 : i' = j <;>
          by_cases h4 : j' = i <;> simp [h1, h2, h3, h4, h, Ne.symm h] <;>
          order

private theorem exists_nonzero_maximal_minor2 {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (R : β → ι → ℂ) (A : ι → β → ℂ)
    (h : (Matrix.of fun s t => ∑ b, A s b * R b t).det ≠ 0) :
    ∃ f : ι → β, (Matrix.of fun s t => R (f s) t).det ≠ 0 := by
  by_contra! hcon
  apply h
  have hrows : (Matrix.of fun s t => ∑ b, A s b * R b t) = fun s => ∑ b, A s b • R b := by
    funext s t
    simp [Finset.sum_apply]
  rw [hrows]
  change Matrix.detRowAlternating (fun s => ∑ b, A s b • R b) = 0
  have h1 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum
    (fun s b => A s b • R b)
  simp only [AlternatingMap.coe_multilinearMap] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h2 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_smul_univ
    (fun s => A s (r s)) (fun s => R (r s))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  have h3 : Matrix.detRowAlternating (fun s => R (r s)) = 0 := hcon r
  rw [h2, h3, smul_zero]

theorem theta_frame_bound_at_threshold :
    FaltingsHeightBounds.FrameNonvanishingThresholdHolds := by
  intro g c hc M hM τ _ hTau
  classical
  set a := Real.pi * c ^ 2 / 2 with haDef
  have ha : 0 < a := by positivity
  set K := ∑' m : Fin g → ℤ, latticeSqNorm m ^ 1 * Real.exp (-(a * latticeSqNorm m)) with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun m => by have := latticeSqNorm_nonneg m; positivity
  have hKEq : K = FaltingsHeightBounds.secondMomentLatticeSum g c := by
    simp only [hK, FaltingsHeightBounds.secondMomentLatticeSum, pow_one, latticeSqNorm, haDef]
  set D := (2 * g + 3) * (2 * Real.exp a / a ^ 2) * K with hD
  have hD0 : 0 ≤ D := by positivity
  set N := Fintype.card (Option (SymmetricIndex g)) with hN
  set M₁ := FaltingsHeightBounds.frameThreshold g c with hDef7
  have hMEq : M₁ = ⌊4 * g / c ^ 2 + 4 * (N + 1) * D + 1⌋₊ + 1 := by
    rw [hDef7, FaltingsHeightBounds.frameThreshold, hD, hKEq, haDef, hN]
  have hM₁ : 4 * g / c ^ 2 + 4 * (N + 1) * D + 1 < (M₁ : ℝ) := by
    rw [hMEq]
    exact_mod_cast Nat.lt_floor_add_one _
  have hMr : (M₁ : ℝ) ≤ M := by exact_mod_cast hM
  have hFourGDivSqNonneg : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have hScaledDNonneg : 0 ≤ 4 * ((N : ℝ) + 1) * D := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMPos10 : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have hMCast2 : 4 * (g : ℝ) ≤ M * c ^ 2 := by
    have : 4 * (g : ℝ) / c ^ 2 ≤ M := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  set ε := D / M with hε
  have hε0 : 0 ≤ ε := by positivity
  have hEpsSmall : 4 * ε * (N + 1) < 1 := by
    rw [hε, show 4 * (D / M) * (N + 1) = 4 * (N + 1) * D / M by ring, div_lt_one (by linarith)]
    linarith
  set A : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ :=
    Matrix.of fun s t => ∑ b, secondDifference (fun k => fourierCoefficient M τ k b) s * thetaValue hMPos10 τ b t
    with hA
  have hentry : ∀ s t, ‖A s t - (if s = t then 1 else 0)‖ ≤ 4 * ε := by
    intro s t
    rw [hA, Matrix.of_apply, sum_quadraticFiniteDifference_mul, ← quadraticFiniteDifference_monomial]
    refine quadraticFiniteDifference_error_le _ _ (fun k hk => ?_) s
    rw [fourier_inversion_thetaValues hc hTau hMPos10]
    refine (normalized_coset_sum_error_bound hc hTau (by exact_mod_cast hMPos10) hMCast2 k hk t).trans ?_
    have hMLeSq : (M : ℝ) ≤ M ^ 2 := by nlinarith
    calc _ = D / (M : ℝ) ^ 2 := by
          simp only [hD, hK, haDef]
          field_simp
      _ ≤ ε := div_le_div_of_nonneg_left hD0 (by positivity) hMLeSq
  have hDetNeZero : A.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun s => ?_
    have hoff : ∀ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ 4 * ε := by
      intro t ht
      have := hentry s t
      have hSNeT : s ≠ t := (Finset.ne_of_mem_erase ht).symm
      simpa only [hSNeT, ite_false, sub_zero] using this
    have hdiag : 1 - 4 * ε ≤ ‖A s s‖ := by
      have := hentry s s
      simp only [ite_true] at this
      have h2 := norm_sub_norm_le (1 : ℂ) (A s s)
      rw [norm_sub_rev] at this
      simp only [norm_one] at h2
      linarith
    calc ∑ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ ∑ _t ∈ Finset.univ.erase s, 4 * ε :=
          Finset.sum_le_sum hoff
      _ = (N - 1 : ℝ) * (4 * ε) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), nsmul_eq_mul,
            Finset.card_univ, ← hN]
          have : 1 ≤ N := Fintype.card_pos
          push_cast [this]
          ring
      _ < 1 - 4 * ε := by nlinarith
      _ ≤ ‖A s s‖ := hdiag
  obtain ⟨f, hf⟩ := exists_nonzero_maximal_minor2 (fun b t => thetaValue hMPos10 τ b t)
    (fun s b => secondDifference (fun k => fourierCoefficient M τ k b) s) hDetNeZero
  exact ⟨fun s => (zeroCharacteristic2 hMPos10, f s), hf⟩

end ArithmeticCore.AbelianHeights2
