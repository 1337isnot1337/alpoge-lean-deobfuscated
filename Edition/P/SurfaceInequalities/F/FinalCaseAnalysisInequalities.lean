/- Reading edition
Proves elementary real inequalities covering the slope cases and uses them, together with
the index and plane bounds, to assemble the final inequality from scheme inputs.
-/

import P.SurfaceInequalities.I.InequalityParameterPropositions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

open Module

namespace scheme_inputs_assembly_holds

lemma final_ineq_large_rank (h T d μ η r : ℝ) (hd : 0 ≤ d) (hη : 0 < η)
    (hr : 3 ≤ r) (hMuLe9 : μ * r ≤ d) (hS : h * T ≤ (μ + η) * d) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have h3 : 3 * μ ≤ d := by
    rcases le_or_gt 0 μ with h0 | h0
    · nlinarith
    · linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 hd, mul_nonneg hη.le hd]

lemma final_ineq_small_defect (h T x d μ η : ℝ) (hη : 0 < η) (hEtaLeOne6 : η ≤ 1)
    (hμ : -η ≤ μ) (hx : h * x ≤ η ^ 2) (hS : h * (T - x) ≤ (μ + η) * (d - μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hEtaLeOne6 hη.le
  nlinarith [sq_nonneg (2 * d - 3 * μ), sq_nonneg μ]

lemma plane_contribution_bound (h x c2 u μ η : ℝ) (hh : 0 < h) (hη : 0 < η) (hμ : -η ≤ μ)
    (hu : u = μ * 2) (hdisc : h * (2 * x - c2) ≤ η) (hidx : h * c2 ≤ u ^ 2)
    (hBound115 : 0 < c2 → 0 ≤ u → 3 * x ≤ c2) :
    h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2 := by
  subst hu
  by_cases hc : 0 < c2
  · by_cases hu0 : 0 ≤ μ * 2
    · have := mul_le_mul_of_nonneg_left (hBound115 hc hu0) hh.le
      nlinarith [sq_nonneg η]
    · have hμ0 : μ < 0 := by linarith
      have : μ ^ 2 ≤ η ^ 2 := by nlinarith
      nlinarith
  · have : h * c2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hc)
    nlinarith [sq_nonneg μ, sq_nonneg η]

lemma final_ineq_three_mu_le (h T x d μ η : ℝ) (hd : 0 ≤ d) (hη : 0 < η) (hEtaLeOne6 : η ≤ 1)
    (hμ : -η ≤ μ) (h3 : 3 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (μ + η) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hEtaLeOne6 hη.le
  have hProdNonneg31 : 0 ≤ (d - μ) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le hd]

lemma final_ineq_two_mu_range (h T x d μ η : ℝ) (hη : 0 < η) (hEtaLeOne6 : η ≤ 1)
    (h3 : d < 3 * μ) (h2 : 2 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (d - 2 * μ) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hEtaLeOne6 hη.le
  have hProdNonneg31 : 0 ≤ (4 * μ - d) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le (show 0 ≤ d by linarith)]

end scheme_inputs_assembly_holds

theorem scheme_inputs_assembly_holds : MainReduction2 := by
  intro hI hF hS hP K W N _ _ _ _ _ Z hFiniteData
  have : Module.Finite K W := hFiniteData.fin
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z hFiniteData
  have hh : 0 < Z.B Z.H Z.H := hFiniteData.coordinateForm.1
  have hDefectFormula : ∀ A A' : Submodule K W,
      degreeDifference Z 0 A A' = Z.B Z.H (Z.c A') - Z.B Z.H (Z.c A) := by
    intro A A'; simp [degreeDifference]
  have hd : 0 ≤ Z.B Z.H (Z.c ⊤) := by
    have := hFiniteData.pos ⊥; rwa [hFiniteData.bot.1, map_zero] at this
  by_cases htop : (⊤ : Submodule K W) = ⊥
  · rw [htop, hFiniteData.bot.1, hFiniteData.bot.2]; simp
  apply le_of_forall_pos_le_add
  intro ε hε
  have hThreeBAddPos : 0 < 3 * Z.B Z.H (Z.c ⊤) + 14 := by linarith
  obtain ⟨η, hη, hEtaLeOne6, hEtaSpec⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) ≤ ε := by
    refine ⟨min 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14)), lt_min one_pos (div_pos hε hThreeBAddPos),
      min_le_left _ _, ?_⟩
    have := min_le_right 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14))
    rwa [le_div_iff₀ hThreeBAddPos] at this
  suffices key : 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2 +
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) by linarith
  obtain ⟨A1, μ, hlt, hAOneSpec2, hμ, hAOneBound, hAOneExtra, hdisc⟩ :=
    hF K W N Z hFiniteData ⊥ (fun e => htop e.symm) η hη
  have hrk : rankDifference (⊥ : Submodule K W) A1 = (finrank K A1 : ℝ) := by
    simp [rankDifference, finrank_bot]
  rw [hDefectFormula, hFiniteData.bot.1, map_zero, sub_zero, hrk] at hAOneSpec2
  simp only [discriminantDefect, hrk, hFiniteData.bot.1, hFiniteData.bot.2, sub_zero] at hdisc
  have hr0 : 0 < finrank K A1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_bot] at this
  have hAOnePos2 := hFiniteData.pos A1
  have hidx1 : Z.B Z.H Z.H * Z.B (Z.c A1) (Z.c A1) ≤ Z.B Z.H (Z.c A1) ^ 2 := by
    have := hidx 0 le_rfl (Z.c A1)
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  rcases (by omega : finrank K A1 = 1 ∨ finrank K A1 = 2 ∨ 3 ≤ finrank K A1)
    with hr | hr | hr
  ·
    rw [hr, Nat.cast_one, mul_one] at hAOneSpec2
    have hStep := hFiniteData.step ⊥ A1 bot_le (by rw [hrk, hr, Nat.cast_one])
    rw [hFiniteData.bot.1, hFiniteData.bot.2, sub_zero, sub_zero] at hStep
    have hLine := hFiniteData.line A1 (Z.c A1) hr (by rw [sub_self]; exact hFiniteData.zero)
    have hx : Z.B Z.H Z.H * Z.ch A1 ≤ η ^ 2 := by
      rw [hStep]
      by_cases hc : Z.B (Z.c A1) (Z.c A1) ≤ 0
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hc, sq_nonneg η]
      · replace hc := not_le.mp hc
        have hf : Z.B Z.f (Z.c A1) ≤ 0 := by
          by_contra hf; replace hf := not_le.mp hf; exact absurd (hLine hf) (not_le.mpr hc)
        have hu : Z.B Z.H (Z.c A1) < 0 := by
          by_contra hu; replace hu := not_lt.mp hu
          have := hcone Z.H (Z.c A1) hh he hc hu; linarith
        nlinarith
    have hs1 := hS K W N Z hFiniteData A1 (μ + η) hAOneExtra
    rw [hDefectFormula, hAOneSpec2] at hs1
    exact scheme_inputs_assembly_holds.final_ineq_small_defect _ _ _ _ μ η hη hEtaLeOne6 hμ hx hs1
  ·
    rw [hr, Nat.cast_ofNat] at hAOneSpec2 hdisc
    have hx := scheme_inputs_assembly_holds.plane_contribution_bound _ _ _ _ μ η hh hη hμ hAOneSpec2 hdisc hidx1
      (hP K W N Z hFiniteData A1 hr)
    by_cases h3 : 3 * μ ≤ Z.B Z.H (Z.c ⊤)
    · have hs1 := hS K W N Z hFiniteData A1 (μ + η) hAOneExtra
      rw [hDefectFormula, hAOneSpec2, mul_comm μ 2] at hs1
      exact scheme_inputs_assembly_holds.final_ineq_three_mu_le _ _ _ _ μ η hd hη hEtaLeOne6 hμ h3 hx hs1
    · replace h3 := not_le.mp h3
      have h2 : 2 * μ ≤ Z.B Z.H (Z.c ⊤) := by linarith
      have hyp : ∀ A'', A1 ≤ A'' →
          degreeDifference Z 0 A1 A'' ≤ (Z.B Z.H (Z.c ⊤) - 2 * μ) * rankDifference A1 A'' := by
        intro A'' hMemA
        rw [hDefectFormula]
        rcases eq_or_lt_of_le hMemA with heq | hlt'
        · subst heq; simp [rankDifference]
        · have hFinrankLt := Submodule.finrank_lt_finrank_of_lt hlt'
          have h1 : 1 ≤ rankDifference A1 A'' := by
            unfold rankDifference
            have : (finrank K A1 : ℝ) + 1 ≤ finrank K A'' := by exact_mod_cast hFinrankLt
            linarith
          have := hFiniteData.pos A''
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
      have hs1 := hS K W N Z hFiniteData A1 _ hyp
      rw [hDefectFormula, hAOneSpec2, mul_comm μ 2] at hs1
      exact scheme_inputs_assembly_holds.final_ineq_two_mu_range _ _ _ _ μ η hη hEtaLeOne6 h3 h2 hx hs1
  ·
    have hs1 := hS K W N Z hFiniteData ⊥ (μ + η) hAOneBound
    rw [hDefectFormula, hFiniteData.bot.1, hFiniteData.bot.2, map_zero, sub_zero, sub_zero] at hs1
    have hr' : (3 : ℝ) ≤ finrank K A1 := by exact_mod_cast hr
    exact scheme_inputs_assembly_holds.final_ineq_large_rank _ _ _ μ η _ hd hη hr' (hAOneSpec2 ▸ hAOnePos2) hs1

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
