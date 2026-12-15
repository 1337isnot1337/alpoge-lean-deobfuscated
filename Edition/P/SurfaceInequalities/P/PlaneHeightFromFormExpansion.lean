/- Reading edition
Expands the bilinear form on a half-difference combination and uses the index and bounded
fibre hypotheses to prove the plane height inequality for rank two pieces.
-/

import P.SurfaceInequalities.I.InequalityParameterPropositions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

open Module

namespace bogomolov_reduction_holds

variable {N : Type} [AddCommGroup N] [Module ℚ N]

theorem bilin_smul_left2 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B (q • u) v = (q : ℝ) * B u v := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

theorem bilin_smul_right (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B u (q • v) = (q : ℝ) * B u v := by
  rw [map_smul, Rat.smul_def]

theorem bilin_half_combination_expand (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ u v, B u v = B v u) (P c D : N) :
    B ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) =
      B P P / 4 + B P c - B P D / 2 + B c c - B c D + B D D / 4 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, bilin_smul_left2, bilin_smul_right]
  rw [hs c P, hs D P, hs D c]
  push_cast
  ring

end bogomolov_reduction_holds

theorem bogomolov_reduction_holds : BogomolovReduction := by
  intro hI hS K W N _ _ _ _ _ Z hBSymm Q hQ hD hComp
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z hBSymm
  obtain ⟨C, hC, hSp⟩ := hS K W N Z hBSymm Q (Z.B Z.H (Z.c Q)) hQ
  have hh : 0 < Z.B Z.H Z.H := hBSymm.coordinateForm.1
  by_contra hZeroCase2
  have hcon := not_le.mp hZeroCase2
  have hix : ∀ P, Z.B Z.H Z.H * Z.B P P ≤ Z.B Z.H P ^ 2 := fun P => by
    simpa using hidx 0 le_rfl P
  have hPairingPos : 0 < Z.B Z.H (Z.c Q) := by
    rcases hComp.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := hix (Z.c Q)
      rw [← h1] at this
      linarith only [this, mul_pos hh hD]
  have hadm : ∀ P, Z.Vojta (Z.c Q - P) →
      Z.B Z.H P ≤ Z.B Z.H (Z.c Q) := fun P hP => by
    have := (hBSymm.hNonneg61 _ hP).2
    simp only [map_sub] at this
    linarith
  obtain ⟨S, hSd⟩ : ∃ S : Set ℝ,
      S = {r | ∃ P, Z.Vojta (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧ r = Z.B P P} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Z.B Z.H (Z.c Q) ^ 2 / Z.B Z.H Z.H, ?_⟩
    rintro r hr
    rw [hSd] at hr
    obtain ⟨P, hP, hHeightNonneg24, rfl⟩ := hr
    have h1 := hadm P hP
    have h2 := hix P
    rw [le_div_iff₀ hh]
    linarith only [h2, mul_le_mul h1 h1 hHeightNonneg24 hPairingPos.le]
  have hEffectiveSelfSub : Z.Vojta (Z.c Q - Z.c Q) := by simpa using hBSymm.zero
  have hcQMem : Z.B (Z.c Q) (Z.c Q) ∈ S := by rw [hSd]; exact ⟨Z.c Q, hEffectiveSelfSub, hComp, rfl⟩
  have hSNonempty : S.Nonempty := ⟨_, hcQMem⟩
  have hRatioPos : 0 < Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    div_pos (mul_pos hh hD) hPairingPos
  have hg : 0 < 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) := by linarith
  have hC3Pos : 0 < 3 * (C + 1) := by linarith
  obtain ⟨x, hx0, hxr⟩ := exists_rat_btwn (lt_min (lt_min (div_pos hg hC3Pos)
    (div_pos (by linarith : 0 < 2 * Z.B (Z.c Q) (Z.c Q)) hC3Pos)) (div_pos hRatioPos hC))
  have hx1 : (x : ℝ) * (3 * (C + 1)) ≤ 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ hC3Pos).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx2 : (x : ℝ) * (3 * (C + 1)) ≤ 2 * Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ hC3Pos).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx3 : (x : ℝ) * C ≤ Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    (le_div_iff₀ hC).mp (hxr.le.trans (min_le_right _ _))
  have hxPos : (0 : ℚ) < x := by exact_mod_cast hx0
  obtain ⟨P, hP, hHeightNonneg24, hPD, hPSpec18⟩ : ∃ P, Z.Vojta (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧
      Z.B (Z.c Q) (Z.c Q) ≤ Z.B P P ∧ sSup S - (x : ℝ) ^ 2 < Z.B P P := by
    have hxSqPos : 0 < (x : ℝ) ^ 2 := pow_pos hx0 2
    obtain ⟨r, hr, hlt⟩ :=
      exists_lt_of_lt_csSup hSNonempty (show sSup S - (x : ℝ) ^ 2 < sSup S by linarith)
    rw [hSd] at hr
    obtain ⟨P0, h0, h1, rfl⟩ := hr
    by_cases hc : Z.B (Z.c Q) (Z.c Q) ≤ Z.B P0 P0
    · exact ⟨P0, h0, h1, hc, hlt⟩
    · exact ⟨Z.c Q, hEffectiveSelfSub, hComp, le_rfl, by linarith⟩
  have hPPPos : 0 < Z.B P P := lt_of_lt_of_le hD hPD
  have hAdmP := hadm P hP
  have hixP := hix P
  have hLP : Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) ≤ Z.B Z.H P := by
    rw [div_le_iff₀ hPairingPos]
    linarith only [hixP, mul_le_mul_of_nonneg_left hAdmP hHeightNonneg24, mul_le_mul_of_nonneg_left hPD hh.le]
  have hfP : 0 < Z.B Z.f P := hcone Z.H P hh he hPPPos hHeightNonneg24
  obtain ⟨X, hXDef⟩ : ∃ X : N, X = (1 / 6 : ℚ) • P := ⟨_, rfl⟩
  have hfX : 0 < Z.B Z.f X := by
    rw [hXDef]; simp only [map_smul, Rat.smul_def]; push_cast; linarith
  have hXX : Z.B X X = Z.B P P / 36 := by
    rw [hXDef]; simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]; push_cast; ring
  have hHX : Z.B Z.H X = Z.B Z.H P / 6 := by
    rw [hXDef]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have hPX : Z.B P X = Z.B P P / 6 := by
    rw [hXDef]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have hCQBound : Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X := by rw [hXX]; linarith
  obtain ⟨m, hm, l, hl, hE⟩ := hBSymm.two Q X hQ hfX hCQBound
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨X', hXPrimeSq, hXAdmissible, hPXData, hXSpec10⟩ : ∃ X' : N, Z.B X' X' = Z.B P P / 36 ∧
      |Z.B Z.H X'| ≤ Z.B Z.H (Z.c Q) ∧ Z.B P X' ≤ Z.B P P / 6 ∧
      Z.Vojta ((m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X') := by
    rcases hE with hE | hE
    · refine ⟨X, hXX, ?_, hPX.le, ?_⟩
      · rw [hHX, abs_le]; constructor <;> linarith
      · have := hBSymm.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
    · refine ⟨-X, ?_, ?_, ?_, ?_⟩
      · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact hXX
      · rw [map_neg, hHX, abs_neg, abs_le]; constructor <;> linarith
      · rw [map_neg, hPX]; linarith
      · have := hBSymm.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
  obtain ⟨E, hEDef⟩ : ∃ E : N, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X' :=
    ⟨_, rfl⟩
  rw [← hEDef] at hXSpec10
  obtain ⟨hSpLeft, hSpRight⟩ := hSp X' (by rw [hXPrimeSq]; positivity) hXAdmissible m hm l hl E hEDef hXSpec10
  have hPE : Z.B P E = ((m : ℝ))⁻¹ * ∑ i, Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 + Z.B P X' := by
    rw [hEDef]; simp only [map_add, map_sub, map_smul, map_sum, Rat.smul_def]; push_cast; ring
  have hLeSup : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) ≤ sSup S := by
    apply le_csSup hbdd
    rw [hSd]
    refine ⟨P - x • E, ?_, ?_, rfl⟩
    · have : Z.c Q - (P - x • E) = (Z.c Q - P) + x • E := by abel
      rw [this]; exact hBSymm.add _ _ hP (hBSymm.smul _ _ hxPos.le hXSpec10)
    · simp only [map_sub, map_smul, Rat.smul_def]
      linarith only [mul_le_mul_of_nonneg_left hSpRight hx0.le, hx3, hLP]
  have hExpand : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) =
      Z.B P P - 2 * x * Z.B P E + x ^ 2 * Z.B E E := by
    have := hBSymm.symm E P
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
    rw [this]; ring
  have key : 0 < (x : ℝ) * (2 * Z.B P E + x * (C + 1)) := by
    linarith only [hExpand, hLeSup, hPSpec18, mul_le_mul_of_nonneg_left hSpLeft (sq_nonneg (x : ℝ))]
  have hPEPos : 0 < 2 * Z.B P E + x * (C + 1) := pos_of_mul_pos_right key hx0.le
  have hmPos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ _i : Fin m, (Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2) <
      ∑ i, Z.B P (Z.c (l i)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, Z.B P (Z.c (l i)) = m * ((m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i))) := by
      field_simp
    rw [this]
    have hlt : Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2 <
        (m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i)) := by
      linarith only [hPE, hPEPos, hPXData]
    exact mul_lt_mul_of_pos_left hlt hmPos
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨T, hTDef⟩ : ∃ T : N, T = (1 / 2 : ℚ) • P + Z.c (l i) - (1 / 2 : ℚ) • Z.c Q := ⟨_, rfl⟩
  have hEffectiveSub : Z.Vojta (Z.c (l i) - T) := by
    have : Z.c (l i) - T = (1 / 2 : ℚ) • (Z.c Q - P) := by rw [hTDef, smul_sub]; abel
    rw [this]; exact hBSymm.smul _ _ (by norm_num) hP
  have h1 := hBSymm.step ⊥ (l i) bot_le (by rw [rankDifference, (hl i).2, finrank_bot]; norm_num)
  have h2 := hBSymm.step (l i) Q (hl i).1 (by rw [rankDifference, (hl i).2, hQ]; norm_num)
  rw [hBSymm.bot.1, hBSymm.bot.2, sub_zero, sub_zero] at h1
  simp only [map_sub, LinearMap.sub_apply] at h2
  have hBSymm2 := hBSymm.symm (Z.c Q) (Z.c (l i))
  have hTT : Z.B T T = Z.B P P / 4 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 +
      Z.B (Z.c (l i)) (Z.c (l i)) - Z.B (Z.c (l i)) (Z.c Q) + Z.B (Z.c Q) (Z.c Q) / 4 := by
    rw [hTDef, bogomolov_reduction_holds.bilin_half_combination_expand Z.B hBSymm.symm]
  have hPT : Z.B P T = Z.B P P / 2 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 := by
    rw [hTDef]; simp only [map_add, map_sub, map_smul, Rat.smul_def]; push_cast; ring
  have hTTPos : 0 < Z.B T T := by rw [hTT]; linarith only [h1, h2, hBSymm2, hi, hPD, hx1]
  have hPTNonneg : 0 ≤ Z.B P T := by rw [hPT]; linarith only [hi, hPD, hx2]
  have hfTPos : 0 < Z.B Z.f T := hcone P T hPPPos hfP hTTPos hPTNonneg
  have := hBSymm.line (l i) T (hl i).2 hEffectiveSub hfTPos
  linarith only [this, hTTPos]

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
