/- Reading edition
Combines nonnegativity of complex algebraic heights, a root estimate from Mahler measure
and an explicit inequality to derive a bound from the assumed height balance.
-/

module

public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
import P.Consequences.M.MahlerMeasureFromRootHeights
import P.Consequences.D.DiscriminantBoundFromMahlerMeasure
import P.Consequences.F.FieldDiscriminantFromGeneratorHouse
import P.Consequences.N.NumberFieldHeightNonnegativity
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module Polynomial IntermediateField StatementData ArithmeticCore.V.Vojta ArithmeticResults.PolynomialGrowth3

private theorem complex_height_nonneg (z : ℂ) : 0 ≤ algebraicComplexHeight z := by
  unfold algebraicComplexHeight
  split_ifs with h
  · have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional h.isIntegral
    have : NumberField ℚ⟮z⟯ := ⟨⟩
    exact height_nonneg23 _ _
  · exact le_rfl

private theorem leading_norm_mul_root_le_mahler {p : ℂ[X]} {w : ℂ}
    (hw : p.IsRoot w) : ‖p.leadingCoeff‖ * ‖w‖ ≤ p.mahlerMeasure := by
  rw [← mul_divByMonic_eq_iff_isRoot.2 hw, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
    leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, mul_comm]
  exact mul_le_mul (le_max_right _ _) (leadingCoeff_le_mahlerMeasure _) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))

private theorem absorb_height_balance_terms {r n d h L e a C : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hnr : n ≤ r) (hh : 0 ≤ h) (hL : 0 ≤ L) (hMahler : L ≤ (r + 1) * r ^ 2 * h)
    (he : 3 * r * ((r + 1) * r ^ 2) + 1 ≤ e)
    (hMainIneq8 : e * h ≤ a + L + (n * (n - 1) * Real.log 2 + (2 * n - 2) * L) +
      (d - 1) * (Real.log 2 + L) + C) :
    L ≤ (r + 1) * r ^ 2 * (a + r ^ 2 * Real.log 2 + C) := by
  have hr : 0 ≤ r := by linarith
  have hK : 0 ≤ (r + 1) * r ^ 2 := by positivity
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h₁ : (n * (n - 1) + (d - 1)) * Real.log 2 ≤ r ^ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hLogTwoNonneg
  have h₂ : (2 * n - 2 + d) * L ≤ 3 * r * L := mul_le_mul_of_nonneg_right (by linarith) hL
  have h₃ : 3 * r * L ≤ 3 * r * ((r + 1) * r ^ 2 * h) :=
    mul_le_mul_of_nonneg_left hMahler (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he hh
  have hA : h ≤ a + r ^ 2 * Real.log 2 + C := by nlinarith
  exact hMahler.trans (mul_le_mul_of_nonneg_left hA hK)

private theorem mahler_parameters_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G' r ∧
      3 ^ ((r + 1) * r ^ 2 * (r.factorial + r ^ 2 +
        G (6 * (r * ((r + 1) * r ^ 2)) + 6 + r))) ≤ G' r := by
  have h := hL.1
  have hFirstIterateBound := h.thousand_le_iterate r
  have hr : r + 2 ≤ G^[2] r := h.add_le_iterate 2 r
  have hRSqLeThirdIterate : r ^ 2 ≤ G^[3] r := h.twice_pow_le (by omega) (by omega)
  have hs : (r + 1) * r ^ 2 ≤ G^[4] r := h.val_prod_le_add (h.up (i := 2) (by omega) (by norm_num)) hRSqLeThirdIterate
  have hA : r * ((r + 1) * r ^ 2) ≤ G^[5] r := h.val_prod_le_add (h.up (i := 2) (by omega) (by norm_num)) hs
  have hProductLeSixthIterate : 6 * (r * ((r + 1) * r ^ 2)) ≤ G^[6] r :=
    h.val_prod_le_add (h.up (i := 2) (by omega) (by norm_num)) hA
  have hIndexJ : 6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G^[7] r :=
    h.val_add_le hProductLeSixthIterate (h.up (i := 2) (by omega) (by norm_num))
  have hg : 6 * (r * ((r + 1) * r ^ 2)) + 6 + r ≤ G^[8] r :=
    h.val_add_le hIndexJ (h.up (i := 2) (by omega) (by norm_num))
  have hC := h.growth_le_step hg
  have hf : r.factorial + r ^ 2 ≤ G^[4] r :=
    h.val_add_le (h.factorial_le_growth (by omega)) hRSqLeThirdIterate
  have hS := h.val_add_le (h.up hf (by norm_num)) hC
  have hN := h.val_prod_le_add (h.up hs (by norm_num)) hS
  exact ⟨hL.le hIndexJ (by norm_num),
    hL.le (h.twice_pow_le (h.up (i := 2) (by omega) (by norm_num)) hN) (by norm_num)⟩

theorem derive_mahler_bound_of_balance : MahlerBoundFromRootHeights := by
  intro G G' hL hBalance r f c hf hDegreeBound hdisc hc hUpper hApplication
  obtain ⟨hFirstGrowthBound, hSecondGrowthBound⟩ := mahler_parameters_le_lift hL r
  set J := 6 * (r * ((r + 1) * r ^ 2)) + 6 with hIndexJ
  set N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r)) with hN
  have hOneLeGPrime : (1 : ℝ) ≤ G' r := by
    exact_mod_cast hL.le (le_trans (by norm_num) (hL.1.thousand_le_iterate r)) (by norm_num)
  set p := f.map (Int.castRingHom ℂ) with hp
  have hFNeZero : f ≠ 0 := hf.ne_zero
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 hFNeZero
  have hMahlerMeasurePos : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp0
  have hfRoots := log_mahler_le_root_height_bound f hf hFNeZero
  rcases p.roots.empty_or_exists_mem with hr0 | ⟨z₀, hz₀⟩
  · rw [← hp, hr0, Multiset.map_zero, Multiset.sum_zero, mul_zero,
      Real.log_nonpos_iff hMahlerMeasurePos.le] at hfRoots
    exact hfRoots.trans hOneLeGPrime
  have hMemRootsIffAevalZero (w : ℂ) : w ∈ p.roots ↔ aeval w f = 0 := by
    rw [mem_roots hp0, IsRoot, ← eval_map_algebraMap, algebraMap_int_eq]
  have halg (w : ℂ) (hw : aeval w f = 0) : IsAlgebraic ℚ w :=
    ⟨f.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hFNeZero,
      by rwa [aeval_map_algebraMap]⟩
  have hMinpolyDegreeLe (w : ℂ) (hw : aeval w f = 0) : (minpoly ℚ w).natDegree ≤ f.natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f]
    refine natDegree_le_of_dvd (minpoly.dvd ℚ w ?_)
      ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hFNeZero)
    rwa [aeval_map_algebraMap]
  obtain ⟨β, hβ, hmax⟩ := p.roots.toFinset.exists_max_image algebraicComplexHeight
    ⟨z₀, Multiset.mem_toFinset.2 hz₀⟩
  have hAevalBetaZero : aeval β f = 0 := (hMemRootsIffAevalZero β).1 (Multiset.mem_toFinset.1 hβ)
  have hBetaIntegral : IsIntegral ℚ β := (halg β hAevalBetaZero).isIntegral
  have : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional hBetaIntegral
  have : NumberField ℚ⟮β⟯ := ⟨⟩
  set x := AdjoinSimple.gen ℚ β with hx
  have hHeightEqBetaHeight : ht x = algebraicComplexHeight β := by simp only [hx, algebraicComplexHeight, halg β hAevalBetaZero, ↓reduceDIte]
  have key (φ : ℚ⟮β⟯ →+* ℂ) (y : ℚ⟮β⟯) : aeval (φ y) f = φ (aeval y f) :=
    aeval_algHom_apply φ.toIntAlgHom y f
  have hxf : aeval x f = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ⟮β⟯ ℂ
    rw [← key, hx, AdjoinSimple.algebraMap_gen ℚ β, hAevalBetaZero, map_zero]
  have hOneLeFinrank : 1 ≤ finrank ℚ ℚ⟮β⟯ := finrank_pos
  have hdn : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree := by
    rw [adjoin.finrank hBetaIntegral]
    exact hMinpolyDegreeLe β hAevalBetaZero
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have hLeadingCoeffNorm : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hOneLeAbsLeadingCoeff : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hFNeZero)
  have hM1 : 1 ≤ p.mahlerMeasure :=
    hOneLeAbsLeadingCoeff.trans (hLeadingCoeffNorm ▸ leadingCoeff_le_mahlerMeasure p)
  have hD0 : c * f.leadingCoeff * f.discr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.2 hFNeZero)) hdisc
  have hH := hBalance (J + r) J ℚ⟮β⟯ (by omega) (by omega) f x (c * f.leadingCoeff * f.discr) hD0
    (Dvd.intro_left c (mul_assoc _ _ _).symm) hxf fun i hi => hApplication i (hi.trans_le hFirstGrowthBound)
  have hAdjoinScaledEqTop : adjoin ℚ {f.leadingCoeff • x} = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hxy : x ∈ adjoin ℚ {f.leadingCoeff • x} := by
      have hx' : x = ((f.leadingCoeff : ℚ⟮β⟯))⁻¹ * (f.leadingCoeff • x) := by
        rw [zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀
          (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 hFNeZero)), one_mul]
      have h := mul_mem (inv_mem (intCast_mem (adjoin ℚ {f.leadingCoeff • x}) f.leadingCoeff))
        (mem_adjoin_simple_self ℚ (f.leadingCoeff • x))
      rwa [← hx'] at h
    refine adjoin_simple_le_iff.2 hxy (algebra_adjoin_le_adjoin ℚ _ ?_)
    rw [hx, ← adjoin.powerBasis_gen hBetaIntegral, (adjoin.powerBasis hBetaIntegral).adjoin_gen_eq_top]
    trivial
  have hF := log_discr_le_of_generator_house ℚ⟮β⟯ (f.leadingCoeff • x) p.mahlerMeasure hM1
    (isIntegral_leadingCoeff_smul f x hxf) hAdjoinScaledEqTop fun φ => by
      rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← hLeadingCoeffNorm]
      exact leading_norm_mul_root_le_mahler
        ((mem_roots hp0).1 ((hMemRootsIffAevalZero _).2 (by rw [key, hxf, map_zero])))
  have hh : 0 ≤ algebraicComplexHeight β := complex_height_nonneg β
  have hS : ∀ w ∈ p.roots, ((minpoly ℚ w).natDegree : ℝ) * algebraicComplexHeight w ≤ r * algebraicComplexHeight β :=
    fun w hw => mul_le_mul (by exact_mod_cast (hMinpolyDegreeLe w ((hMemRootsIffAevalZero w).1 hw)).trans hDegreeBound)
      (hmax w (Multiset.mem_toFinset.2 hw)) (complex_height_nonneg w) (Nat.cast_nonneg _)
  have hsum := Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 hS)
  have hcard : ((p.roots.map fun z => ((minpoly ℚ z).natDegree : ℝ) * algebraicComplexHeight z).card : ℝ) ≤
      r := by
    rw [Multiset.card_map]
    exact_mod_cast (card_roots' p).trans (natDegree_map_le.trans hDegreeBound)
  have hMahler : Real.log p.mahlerMeasure ≤ (r + 1) * r ^ 2 * ht x := by
    rw [hHeightEqBetaHeight]
    calc Real.log p.mahlerMeasure ≤ ((f.natDegree : ℝ) + 1) * (_ • (r * algebraicComplexHeight β)) :=
          hfRoots.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ (r + 1) * (r * (r * algebraicComplexHeight β)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right hDegreeBound 1)
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by positivity)
      _ = (r + 1) * r ^ 2 * algebraicComplexHeight β := by ring
  have hcle : |(c : ℝ)| ≤ r.factorial := by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast r.factorial_pos) ((abs_dvd c _).2 hUpper)
  have hLogAbsProduct : Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| =
      Real.log |(c : ℝ)| + Real.log |(f.leadingCoeff : ℝ)| + Real.log |(f.discr : ℝ)| := by
    push_cast
    rw [abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hLogAbsCLeLogFactorial : Real.log |(c : ℝ)| ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) hcle
  have hLogLeadingCoeffLe : Real.log |(f.leadingCoeff : ℝ)| ≤ Real.log p.mahlerMeasure :=
    Real.log_le_log (by positivity) (hLeadingCoeffNorm ▸ leadingCoeff_le_mahlerMeasure p)
  have hPositiveDegreeBound := log_discr_le_mahler_bound f (hOneLeFinrank.trans hdn)
  have hd : (0 : ℝ) < finrank ℚ ℚ⟮β⟯ := by exact_mod_cast hOneLeFinrank
  rw [Real.log_mul two_ne_zero hMahlerMeasurePos.ne'] at hF
  have hF' : Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ ≤
      (finrank ℚ ℚ⟮β⟯ - 1) * (Real.log 2 + Real.log p.mahlerMeasure) := by
    rw [div_le_iff₀ hd]
    linarith
  rw [← hp] at hPositiveDegreeBound
  rw [hLogAbsProduct] at hH
  have hDegreeFinrankEstimate := absorb_height_balance_terms (r := r) (n := f.natDegree) (d := finrank ℚ ℚ⟮β⟯)
    (e := (J : ℝ) / 2 - 2) (a := Real.log r.factorial) (C := (G (J + r) : ℝ))
    (by exact_mod_cast hOneLeFinrank) (by exact_mod_cast hdn) (by exact_mod_cast hDegreeBound)
    (height_nonneg23 _ x) (Real.log_nonneg hM1) hMahler
    (le_of_eq (by rw [hIndexJ]; push_cast; ring)) (by linarith)
  have hfac : Real.log r.factorial ≤ r.factorial := Real.log_le_self (by positivity)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogMahlerLeN : Real.log p.mahlerMeasure ≤ N := by
    rw [hN]
    push_cast
    refine hDegreeFinrankEstimate.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (r : ℝ)]
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc p.mahlerMeasure = Real.exp (Real.log p.mahlerMeasure) := (Real.exp_log hMahlerMeasurePos).symm
    _ ≤ Real.exp N := Real.exp_le_exp.2 hLogMahlerLeN
    _ = Real.exp 1 ^ N := by rw [← Real.exp_one_pow]
    _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le h3 N
    _ ≤ G' r := by exact_mod_cast hSecondGrowthBound

end ArithmeticResults.HomogeneousMap
