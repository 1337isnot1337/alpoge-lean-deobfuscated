/- Reading edition
Bounds 4 exp(−4π) by one half and absorbs a proportional error term to obtain a doubled
bound for a finite extended nonnegative quantity.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds
public import P.Consequences.S.SlashActionCosetSumInvariance
public import P.Consequences.S.SlashCuspExpansionAtLevelWidth
public import P.Consequences.E.ExponentialTailSeriesComparison
public import P.Consequences.M.ModularDomainStripComparisons
public import P.Consequences.S.StripIntegralUnitDecomposition
public import P.Consequences.P.PeterssonNormFundamentalDomainSum

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma exp_neg_four_pi_le_eighth : exp (-4 * π) ≤ 1 / 8 := by
  have h1 : 4 * π + 1 ≤ exp (4 * π) := Real.add_one_le_exp _
  have h2 : (8 : ℝ) ≤ exp (4 * π) := by linarith [Real.pi_gt_three]
  rw [show -4 * π = -(4 * π) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

private lemma four_exp_neg_four_pi_le_half : 4 * ENNReal.ofReal (exp (-4 * π)) ≤ 1 / 2 := by
  have h : 4 * ENNReal.ofReal (exp (-4 * π)) = ENNReal.ofReal (4 * exp (-4 * π)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [h, h2]
  exact ENNReal.ofReal_le_ofReal (by linarith [exp_neg_four_pi_le_eighth])

private lemma le_twice_of_le_add_mul_half {P L c : ℝ≥0∞} (hP : P ≠ ⊤) (hc : c ≤ 1 / 2)
    (h : P ≤ L + c * P) : P ≤ 2 * L := by
  have h1 : c * P ≤ P / 2 := by
    calc c * P ≤ 1 / 2 * P := by gcongr
      _ = P / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h3 : P / 2 ≤ L := by
    have := tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl h1))
    rwa [ENNReal.sub_half hP] at this
  calc P = P / 2 + P / 2 := (ENNReal.add_halves P).symm
    _ = 2 * (P / 2) := (two_mul _).symm
    _ ≤ 2 * L := by gcongr

theorem integral_bound_of_error_absorption : TailContractionOfStripFormula := by
  intro hPeriodBound4 hStripEstimate M f hM
  have hMBound : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hOrderFinite : ∀ (γ : SL(2, ℤ)) (Y : ℝ), 0 < Y →
      squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (truncatedVerticalStrip M Y) ≠ ⊤ := by
    intro γ Y hY
    obtain ⟨b, hNonneg6, hb⟩ := exists_slash_q_expansion_at_level hM f γ
    exact (hPeriodBound4 _ M Y b hMBound hY hNonneg6 hb).2
  have hLift3 : ∀ Y : ℝ, truncatedVerticalStrip 1 Y ⊆ truncatedVerticalStrip M Y := fun Y τ hτ ↦
    ⟨hτ.1, lt_of_lt_of_le hτ.2.1 hM1, hτ.2.2⟩
  have hcover : ∀ (h : ℍ → ℂ) (Y : ℝ),
      squareNormIntegral h (ModularGroup.fd ∩ {τ | Y ≤ τ.im}) ≤
        squareNormIntegral h (truncatedVerticalStrip 1 Y) + squareNormIntegral (h ∣[(2 : ℤ)] ModularGroup.T⁻¹) (truncatedVerticalStrip 1 Y) := by
    intro h Y
    calc squareNormIntegral h (ModularGroup.fd ∩ {τ | Y ≤ τ.im})
        ≤ squareNormIntegral h (truncatedVerticalStrip 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' truncatedVerticalStrip 1 Y) :=
          integral_mono_set _ (fd_above_subset_strip_union_inv_shift Y)
      _ ≤ _ := norm_sq_integral_union_le _ _ _
      _ = _ := by rw [hStripEstimate h ModularGroup.T⁻¹ _ (measurable_set_coe_image_strip 1 Y)]
  have hfd : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M,
      squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ≠ ⊤ := by
    intro σ
    have hY : (0 : ℝ) < 1 / 2 := by norm_num
    have hsub : ModularGroup.fd ⊆ ModularGroup.fd ∩ {τ | 1 / 2 ≤ τ.im} :=
      fun τ hτ ↦ ⟨hτ, fd_subset_im_ge_half hτ⟩
    refine ne_top_of_le_ne_top ?_ ((integral_mono_set _ hsub).trans (hcover _ _))
    rw [← SlashAction.slash_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (hOrderFinite _ _ hY) (integral_mono_set _ (hLift3 _)),
        ne_top_of_le_ne_top (hOrderFinite _ _ hY) (integral_mono_set _ (hLift3 _))⟩
  have hP := petersson_norm_eq_tsum_square_integrals hM f hfd
  refine ⟨hP, ?_⟩
  rw [hP]
  set P := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd
    with hPEq
  have hNeTop6 : P ≠ ⊤ := hP ▸ ENNReal.ofReal_ne_top
  have hInnerEq : ∀ Y : ℝ,
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip M Y) =
        M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip 1 Y) := by
    intro Y
    simp_rw [squareNormIntegral_strip_eq_sum _ M Y]
    have hs := fun (g : ℍ → ℂ) (γ : SL(2, ℤ)) ↦ hStripEstimate g γ _ (measurable_set_coe_image_strip 1 Y)
    simp_rw [← hs]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
    simp_rw [tsum_slash_inv_coset_rep_invariant f _ (fun h ↦ squareNormIntegral h (truncatedVerticalStrip 1 Y))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hBase4 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip 1 1) ≤ 2 * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd +
            squareNormIntegral (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T) ModularGroup.fd) := by
          refine ENNReal.tsum_le_tsum fun σ ↦ ?_
          refine (integral_mono_set _ unit_strip_subset_fd_union_shift).trans ((norm_sq_integral_union_le _ _ _).trans ?_)
          rw [hStripEstimate _ ModularGroup.T _ measurable_set_coe_fundamental_domain]
      _ = 2 * P := by
          rw [ENNReal.tsum_add, tsum_slash_inv_coset_rep_invariant f _ (fun h ↦ squareNormIntegral h ModularGroup.fd)]
          exact (two_mul P).symm
  have hSumAux18 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip M (2 * M)) ≤
        ENNReal.ofReal (exp (-4 * π)) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip M 1) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun σ ↦ ?_
    obtain ⟨b, hNonneg6, hb⟩ := exists_slash_q_expansion_at_level hM f (σ.out)⁻¹
    rw [(hPeriodBound4 _ M (2 * M) b hMBound (by positivity) hNonneg6 hb).1, (hPeriodBound4 _ M 1 b hMBound one_pos hNonneg6 hb).1]
    exact tsum_exp_tail_le_exp_mul_tsum M hM b
  set E := ENNReal.ofReal (exp (-4 * π)) with hE
  set X := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
    squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip 1 (2 * M)) with hX
  have hSizeBound2 : X ≤ 2 * E * P := by
    have hMNonneg3 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have key : (M : ℝ≥0∞) * X ≤ M * (2 * E * P) := by
      calc (M : ℝ≥0∞) * X = _ := (hInnerEq _).symm
        _ ≤ E * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip M 1) := hSumAux18
        _ = E * (M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip 1 1)) := by
            rw [hInnerEq 1]
        _ ≤ E * (M * (2 * P)) := by gcongr
        _ = M * (2 * E * P) := by ring
    exact (ENNReal.mul_le_mul_iff_right hMNonneg3 (ENNReal.natCast_ne_top M)).mp key
  have htail : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | 2 * M ≤ τ.im}) ≤
        4 * E * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (truncatedVerticalStrip 1 (2 * M)) +
            squareNormIntegral (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T⁻¹)
              (truncatedVerticalStrip 1 (2 * M))) :=
          ENNReal.tsum_le_tsum fun σ ↦ hcover _ _
      _ = 2 * X := by
          rw [ENNReal.tsum_add,
            tsum_slash_inv_coset_rep_invariant f _ (fun h ↦ squareNormIntegral h (truncatedVerticalStrip 1 (2 * M)))]
          exact (two_mul X).symm
      _ ≤ 2 * (2 * E * P) := by gcongr
      _ = 4 * E * P := by ring
  have hsplit : P ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) +
        4 * E * P := by
    refine le_trans ?_ (add_le_add le_rfl htail)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun σ ↦ (integral_mono_set _ ?_).trans (norm_sq_integral_union_le _ _ _)
    intro τ hτ
    rcases le_total τ.im (2 * M) with h | h
    · exact Or.inl ⟨hτ, h⟩
    · exact Or.inr ⟨hτ, h⟩
  exact le_twice_of_le_add_mul_half hNeTop6 four_exp_neg_four_pi_le_half hsplit

end ArithmeticResults
