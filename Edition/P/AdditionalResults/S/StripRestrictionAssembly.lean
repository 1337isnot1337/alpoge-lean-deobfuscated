/- Reading edition
Combines height-band counts, good-region counts, and logarithmic arithmetic bounds to
prove the restriction count of order r⁻² log(Y/η)² on the truncated fundamental strip.
-/

import Mathlib
import P.AdditionalResults.H.HeightBandRestrictionCount
import P.AdditionalResults.H.HighStripGoodRegionRestriction
import P.AdditionalResults.E.ExponentialSumGrowthShifts
import P.AdditionalResults.G.GridCellDiameterBounds
import P.AdditionalResults.T.TaylorTruncationAtOrigin

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.StripRestriction

open Metric ModularUnlikelyIntersections.A.DiskCovering

theorem log_ratio_bounds (Y η A : ℝ) (δ : ℕ) (hY : 2 ≤ Y) (hEtaPos18 : 0 < η) (hEtaLeQuarter2 : η ≤ 1 / 4) (hA : 4 ≤ A) :
    2 ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (Y / η) ∧
      Real.log (Y + 1) ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (A * (Y + 2) ^ (2 * δ) / η) ∧
      Real.log (A * (Y + 2) ^ (2 * δ) / η) ≤ (A + 2 * δ + 1) * Real.log (Y / η) := by
  have hi : 4 ≤ 1 / η := by rw [le_div_iff₀ hEtaPos18]; linarith
  have hYDivEtaEq : Y / η = Y * (1 / η) := by ring
  have hFourYLeYDivEta : 4 * Y ≤ Y / η := by rw [hYDivEtaEq]; nlinarith
  have hℓ : 2 ≤ Real.log (Y / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / η) ≤ Real.log (Y / η) :=
    Real.log_le_log (by positivity) (by rw [hYDivEtaEq]; nlinarith)
  have h3 : Real.log (Y + 1) ≤ Real.log (Y / η) := Real.log_le_log (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have hOneLeADivEta : 1 ≤ A * (Y + 2) ^ (2 * δ) / η := by
    rw [le_div_iff₀ hEtaPos18]
    nlinarith
  refine ⟨hℓ, h1, h2, h3, Real.log_nonneg hOneLeADivEta, ?_⟩
  have hle : A * (Y + 2) ^ (2 * δ) / η ≤ A * (Y / η) ^ (2 * δ + 1) := by
    rw [pow_succ, div_eq_mul_one_div (A * _), mul_assoc]
    have : (Y + 2) ^ (2 * δ) ≤ (Y / η) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have : 1 / η ≤ Y / η := by rw [hYDivEtaEq]; nlinarith
    gcongr
  refine (Real.log_le_log (by linarith) hle).trans ?_
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  push_cast
  nlinarith


theorem combined_error_le_quadratic_bound {D C1 cardBound4 E ℓ hVolumeBound Λ lL logNum logTwo cardCount matrixCentralizer c2 BinaryPolynomial2 stripRegion stripUpper G : ℝ} (hD : 0 ≤ D) (hScaleNonneg13 : 0 ≤ hVolumeBound)
    (hLambdaNonneg : 0 ≤ Λ) (hLambdaBound9 : Λ ≤ D * hVolumeBound * ℓ) (hTwoLeEll2 : 2 ≤ ℓ) (hC1SuccNonneg : 0 ≤ C1 + 1) (hLogLNonneg : 0 ≤ lL)
    (hLogLLe3 : lL ≤ C1 * ℓ) (hC2Le6 : c2 ≤ BinaryPolynomial2) (hTwentyLeC : 0 ≤ c2) (hcz : matrixCentralizer = cardCount) (hCardLeBound3 : cardCount ≤ cardBound4)
    (hCardNonneg8 : 0 ≤ cardCount) (hStripLe : stripRegion ≤ stripUpper) (hAuxBoundSign : 0 ≤ stripRegion) (hG : G ≤ E * hVolumeBound) (hGNonneg : 0 ≤ G)
    (hRatioLeThreeEll : logNum / logTwo + 2 ≤ 3 * ℓ) (hRatioAddNonneg : 0 ≤ logNum / logTwo + 2) :
    (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ + c2 * ((lL / Real.pi + 2) * Λ) + matrixCentralizer * (4 * Λ) +
      cardCount * (logNum / logTwo + 2) * stripRegion * G ≤
      ((C1 + 1) * D + BinaryPolynomial2 * (C1 + 1) * D + 2 * cardBound4 * D + 2 * cardBound4 * stripUpper * E) * hVolumeBound * ℓ ^ 2 := by
  have hπ := Real.pi_gt_three
  have hLogDivPiLe : lL / Real.pi ≤ lL := div_le_self hLogLNonneg (by linarith)
  have hLogDivTwoPiLe : lL / (2 * Real.pi) ≤ lL := div_le_self hLogLNonneg (by linarith)
  have hUpperNonneg2 : 0 ≤ cardBound4 := hCardNonneg8.trans hCardLeBound3
  have hDMulNonneg : 0 ≤ D * hVolumeBound := mul_nonneg hD hScaleNonneg13
  have hC1SuccEllNonneg : 0 ≤ (C1 + 1) * ℓ := mul_nonneg hC1SuccNonneg (by linarith)
  have hm : lL / Real.pi + 2 ≤ (C1 + 1) * ℓ := by nlinarith
  have t1 : (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ ≤ (C1 + 1) * D * hVolumeBound * ℓ ^ 2 := by
    have hm1 : max (lL / (2 * Real.pi) - 0) 0 + 2 ≤ (C1 + 1) * ℓ := by
      rw [sub_zero, max_eq_left (div_nonneg hLogLNonneg (by positivity))]
      nlinarith
    calc _ ≤ ((C1 + 1) * ℓ) * (D * hVolumeBound * ℓ) := mul_le_mul hm1 hLambdaBound9 hLambdaNonneg hC1SuccEllNonneg
      _ = _ := by ring
  have t2 : c2 * ((lL / Real.pi + 2) * Λ) ≤ BinaryPolynomial2 * (C1 + 1) * D * hVolumeBound * ℓ ^ 2 := by
    have : (lL / Real.pi + 2) * Λ ≤ ((C1 + 1) * ℓ) * (D * hVolumeBound * ℓ) := mul_le_mul hm hLambdaBound9 hLambdaNonneg hC1SuccEllNonneg
    calc _ ≤ BinaryPolynomial2 * (((C1 + 1) * ℓ) * (D * hVolumeBound * ℓ)) :=
          mul_le_mul hC2Le6 this (by positivity) (hTwentyLeC.trans hC2Le6)
      _ = _ := by ring
  have hLambdaTermLe : matrixCentralizer * (4 * Λ) ≤ 2 * cardBound4 * D * hVolumeBound * ℓ ^ 2 := by
    rw [hcz]
    have h4 : 4 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    have : 4 * Λ ≤ 2 * (D * hVolumeBound * ℓ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 hDMulNonneg
      nlinarith
    calc _ ≤ cardBound4 * (2 * (D * hVolumeBound * ℓ ^ 2)) := mul_le_mul hCardLeBound3 this (by positivity) hUpperNonneg2
      _ = _ := by ring
  have hGTermLe : cardCount * (logNum / logTwo + 2) * stripRegion * G ≤ 2 * cardBound4 * stripUpper * E * hVolumeBound * ℓ ^ 2 := by
    have hThreeEllLeTwoSq : 3 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    calc _ ≤ cardBound4 * (2 * ℓ ^ 2) * stripUpper * (E * hVolumeBound) := by
          refine mul_le_mul ?_ hG hGNonneg (mul_nonneg (mul_nonneg hUpperNonneg2 (by positivity)) (hAuxBoundSign.trans hStripLe))
          refine mul_le_mul ?_ hStripLe hAuxBoundSign (mul_nonneg hUpperNonneg2 (by positivity))
          exact mul_le_mul hCardLeBound3 (hRatioLeThreeEll.trans hThreeEllLeTwoSq) hRatioAddNonneg hUpperNonneg2
      _ = _ := by ring
  have : ((C1 + 1) * D + BinaryPolynomial2 * (C1 + 1) * D + 2 * cardBound4 * D + 2 * cardBound4 * stripUpper * E) * hVolumeBound * ℓ ^ 2 =
      (C1 + 1) * D * hVolumeBound * ℓ ^ 2 + BinaryPolynomial2 * (C1 + 1) * D * hVolumeBound * ℓ ^ 2 + 2 * cardBound4 * D * hVolumeBound * ℓ ^ 2 +
        2 * cardBound4 * stripUpper * E * hVolumeBound * ℓ ^ 2 := by ring
  linarith

end ModularUnlikelyIntersections.A.StripRestriction

namespace ModularUnlikelyIntersections.A

open Metric ModularUnlikelyIntersections.A.DiskCovering ModularUnlikelyIntersections.A.StripRestriction

set_option maxHeartbeats 400000 in
theorem strip_restriction_of_local (jacobianTransfer : LocalRestrictionCount) (h7 : UniformTaylorDomOnStrip) : StripRestrictionCount := by
  intro N δ g m p hg
  classical
  obtain ⟨K, auxConst, hConstProp, hT⟩ := q_expansion_truncation N δ g hg
  obtain ⟨D, hD, hDSpec⟩ := restricts_on_height_band jacobianTransfer h7 N δ g m p hg
  set A : ℝ := max 4 ((auxConst + K) * m * (δ + 1) * 2 ^ δ) with hADef
  have hFourLeA : 4 ≤ A := le_max_left _ _
  set C1 : ℝ := A + 2 * δ + 1 with hOneLe2
  set cardBound4 : ℝ := 1 + p * m * (K + 1) * δ with hSetAux3
  set E : ℝ := (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) ^ 2 with hE
  refine ⟨(C1 + 1) * D + p * (K + 1) ^ 2 * (C1 + 1) * D + 2 * cardBound4 * D + 2 * cardBound4 * (K + 1) ^ p * E, ?_⟩
  intro ι _ J _ c w r η Y hι hJ hc hNonzero hr0 hr1 hEtaPos18 hEtaLeQuarter2 hY
  set L : ℝ := A * (Y + 2) ^ (2 * δ) / η with hLDef
  obtain ⟨hTwoLeEll2, hEllUpper2, hBoundProp, hLLower, hLogLNonneg, hLogLLe3⟩ := log_ratio_bounds Y η A δ hY hEtaPos18 hEtaLeQuarter2 hFourLeA
  set ℓ := Real.log (Y / η) with hEllDef
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have hEtaMulLEq : η * L = A * (Y + 2) ^ (2 * δ) := by rw [hLDef]; field_simp
  have hFourLeL : 4 ≤ L := by
    have : 4 * η ≤ A * (Y + 2) ^ (2 * δ) := by nlinarith
    rw [hLDef, le_div_iff₀ hEtaPos18]
    linarith
  have hBoundLeEtaL : (auxConst + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L := by
    rw [hEtaMulLEq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hne' : ∀ a, ∃ α, taylorCoeffMatrix K g (w a α) ≠ 0 := by
    intro a
    obtain ⟨α, u, hu, hNonzero⟩ := hNonzero a
    exact ⟨α, (hT (w a α)).2 ⟨u, hu, by rwa [← hc a α u hu]⟩⟩
  have hH := restricts_on_good_region derivation_descent g c w r η L auxConst Y m hr0 hEtaPos18.le hFourLeL hConstProp (by linarith) hJ hBoundLeEtaL
    (fun a α => (hT (w a α)).1) hne' hc
  have hOffsetNonneg : ∀ a l, 0 ≤ coefficientNormSum K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hinj : Function.Injective (integerFrequencies K) := fun x y h => Fin.ext (by simpa [integerFrequencies] using h)
  have hA2 := fun a => exceptionalSetCover (Fin (K + 1)) (coefficientNormSum K g w a) (integerFrequencies K) L (hOffsetNonneg a) hinj (by linarith)
  choose cs hcs using hA2
  have hfin : ∀ (T : Type) [Fintype T] (U : T → Set ℂ) (M : ℝ), (∀ t, RestrictsWithDiagonal c r η (U t) M) →
      RestrictsWithDiagonal c r η (⋃ t, U t) (Fintype.card T * M) := by
    intro T _ U M hU
    have := restricts_iUnion ι J c r η (Fintype.card T) (fun j => U ((Fintype.equivFin T).symm j))
      (fun _ => M) (fun j => hU _)
    refine restricts_mono c r η this ?_ (by simp)
    intro u hu
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin T t, by simpa using ht⟩
  have hLifted := hDSpec ι J c w r η hι hJ hc hNonzero hr0 hr1 hEtaPos18 hEtaLeQuarter2
  set Λ := D * r⁻¹ ^ 2 * Real.log (1 / η) with hΛ
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 := hLifted 0 (Real.log L / (2 * Real.pi))
  have h2 := hfin (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2))
    (fun x => R ∩ {u | (-cs x.1 x.2 - Real.log L) / (2 * Real.pi) ≤ u.im ∧
      u.im ≤ (-cs x.1 x.2 + Real.log L) / (2 * Real.pi)})
    ((Real.log L / Real.pi + 2) * Λ) (fun x => restricts_mono c r η (hLifted _ _) le_rfl (by
      apply le_of_eq
      congr 1
      rw [show (-cs x.1 x.2 + Real.log L) / (2 * Real.pi) - (-cs x.1 x.2 - Real.log L) / (2 * Real.pi)
        = Real.log L / Real.pi by field_simp; ring, max_eq_left (div_nonneg hLogLNonneg hπ.le)]))
  have h3 := hfin {z // z ∈ exceptionalRoots K g w}
    (fun z => R ∩ {u | (z : ℂ).im - 1 ≤ u.im ∧ u.im ≤ (z : ℂ).im + 1}) (4 * Λ)
    (fun z => restricts_mono c r η (hLifted _ _) le_rfl (by
      apply le_of_eq
      rw [show (z : ℂ).im + 1 - ((z : ℂ).im - 1) = 2 by ring]
      norm_num))
  have hCombined := restricts_union c r η (restricts_union c r η (restricts_union c r η h1 h2) h3) hH
  refine restricts_mono c r η hCombined ?_ ?_
  ·
    rintro u ⟨hR, huCond⟩
    have hOneLeUIm : 1 ≤ u.im := hR.2.2
    by_cases hq : L * ‖expTwoPiI u‖ ≤ 1
    · by_cases hg' : ∀ a, Good (coefficientNormSum K g w a) (integerFrequencies K) L (-2 * Real.pi * u.im)
      · by_cases hz : ∀ z ∈ exceptionalRoots K g w, 1 ≤ ‖u - z‖
        · exact Or.inr ⟨hR, huCond, hq, hg', hz⟩
        · push Not at hz
          obtain ⟨z, hzMem, hzProp⟩ := hz
          refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨z, hzMem⟩, hR, ?_⟩))
          have := Complex.abs_im_le_norm (u - z)
          rw [Complex.sub_im, abs_le] at this
          constructor <;> simp only <;> linarith
      · push Not at hg'
        obtain ⟨a, ha⟩ := hg'
        obtain ⟨j, hj⟩ := hcs a _ ha
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, j), hR, ?_⟩)))
        rw [abs_lt] at hj
        constructor
        · rw [div_le_iff₀ (by positivity)]; nlinarith
        · rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine Or.inl (Or.inl (Or.inl ⟨hR, by linarith, ?_⟩))
      push Not at hq
      rw [norm_expTwoPiI2] at hq
      have hLogPos := Real.log_pos hq
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hLogPos
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  ·
    have hScaleNonneg13 : 0 ≤ r⁻¹ ^ 2 := by positivity
    have hLambdaBound9 : Λ ≤ D * r⁻¹ ^ 2 * ℓ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_left hBoundProp (by positivity)
    have hLambdaNonneg : 0 ≤ Λ := by rw [hΛ]; positivity
    have hLogDivPiLe : Real.log L / Real.pi ≤ Real.log L := div_le_self hLogLNonneg (by linarith [Real.pi_gt_three])
    have hLogDivTwoPiLe : Real.log L / (2 * Real.pi) ≤ Real.log L :=
      div_le_self hLogLNonneg (by linarith [Real.pi_gt_three])
    have hCardLeBound3 : ((exceptionalRoots K g w).card : ℝ) ≤ cardBound4 := by
      have hn : (exceptionalRoots K g w).card ≤ 1 + p * m * (K + 1) * δ := by
        unfold exceptionalRoots
        refine (Finset.card_insert_le _ _).trans ?_
        have hs : (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
            (auxiliaryStatement2 K g w x.1 x.2.1 x.2.2).roots.toFinset).card ≤
            Fintype.card (Σ a, J a × Fin (K + 1)) * δ := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun x _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (natDegree_polyOfCoeffs_le _))).trans ?_
          simp
        have hc : Fintype.card (Σ a, J a × Fin (K + 1)) ≤ p * m * (K + 1) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_prod, Fintype.card_fin]
          calc ∑ a, Fintype.card (J a) * (K + 1) ≤ ∑ _a : ι, m * (K + 1) :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hJ a)
            _ = Fintype.card ι * (m * (K + 1)) := by simp
            _ ≤ p * (m * (K + 1)) := Nat.mul_le_mul_right _ hι
            _ = p * m * (K + 1) := by ring
        have := Nat.mul_le_mul_right δ hc
        omega
      rw [hSetAux3]
      exact_mod_cast hn
    have hCardNonneg8 : (0 : ℝ) ≤ (exceptionalRoots K g w).card := by positivity
    have hUpperNonneg2 : 0 ≤ cardBound4 := hCardNonneg8.trans hCardLeBound3
    have hC2Le6 : (Fintype.card (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2)) : ℝ) ≤ p * (K + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (by positivity)
    have hStripLe : ((K : ℝ) + 1) ^ Fintype.card ι ≤ ((K : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) hι
    have hSqLeEInvRSq : (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2 ≤ E * r⁻¹ ^ 2 := by
      have hri : 4 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr0]; linarith
      have : 8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2 ≤ (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) * r⁻¹ := by
        rw [show 8 / (r * (1 / (2 * (δ : ℝ) + 2))) = 8 / (1 / (2 * (δ : ℝ) + 2)) * r⁻¹ by
          field_simp]
        linarith
      rw [hE, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) this 2
    have hHalfLeLog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hRatioLeThreeEll : Real.log (Y + 1) / Real.log 2 + 2 ≤ 3 * ℓ := by
      have hEllLeTwoEllLogTwo : ℓ ≤ 2 * ℓ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hHalfLeLog2 (show 0 ≤ 2 * ℓ by linarith)
        linarith
      have : Real.log (Y + 1) / Real.log 2 ≤ 2 * ℓ := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hC1SuccNonneg : 0 ≤ C1 + 1 := by rw [hOneLe2]; linarith [hFourLeA, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]
    exact combined_error_le_quadratic_bound hD hScaleNonneg13 hLambdaNonneg hLambdaBound9 hTwoLeEll2 hC1SuccNonneg hLogLNonneg hLogLLe3 hC2Le6 (by positivity) (by rw [Fintype.card_coe]) hCardLeBound3
      hCardNonneg8 hStripLe (by positivity) hSqLeEInvRSq (by positivity) hRatioLeThreeEll
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Y + 1 by linarith); positivity)

end ModularUnlikelyIntersections.A
