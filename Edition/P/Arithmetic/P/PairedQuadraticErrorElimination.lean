/- Reading edition
Relates two quartic expressions through the octic equation and uses valuation estimates to
replace approximate paired quadratic relations with exact ones after adjusting eighth
roots of −1.
-/

import P.Arithmetic.O.OcticValueContextsAndReductions

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

def shiftedQuarticDifference {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem quartic_defects_eq_of_octic {B : Type} [CommRing B] (x t z hOneLeZ2 topGram al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : hOneLeZ2 ^ 8 = -1)
    (h2 : topGram ^ 8 = -1) (ha : al ^ 4 = 2) :
    shiftedQuarticDifference al (x ^ 2 + (hOneLeZ2 * t) ^ 2 - al * (z * topGram)) (z * topGram) (x * (hOneLeZ2 * t)) =
      shiftedQuarticDifference al (z ^ 2 + topGram ^ 2 - al * (x * (hOneLeZ2 * t))) (x * (hOneLeZ2 * t)) (z * topGram) := by
  unfold shiftedQuarticDifference
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * topGram) ^ 4 - (x * (hOneLeZ2 * t)) ^ 4) * ha

theorem representation_of_paired_quadratics {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (hOneLeZ2 topGram al : F) (h1 : hOneLeZ2 ^ 8 = -1)
    (h2 : topGram ^ 8 = -1) (ha : al ^ 4 = 2) (hFirstProduct : a 0 ^ 2 + (hOneLeZ2 * a 1) ^ 2 - al * (a 2 * topGram) = 0)
    (hSecondProduct : a 2 ^ 2 + topGram ^ 2 - al * (a 0 * (hOneLeZ2 * a 1)) = 0) : OctavicParametrization (pairing_radical_bound a) := by
  refine ⟨1, al, a 0, hOneLeZ2 * a 1, a 2, topGram, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pairing_radical_bound]
  · simp [pairing_radical_bound, mul_pow, h1]
  · simp [pairing_radical_bound]
  · simp [pairing_radical_bound, h2, h3]
  · linear_combination hFirstProduct
  · linear_combination hSecondProduct

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => encoding_of_combined_input K t

theorem size_eq_one_of_pow_eight_eq_neg_one {z : A} (hz : z ^ 8 = -1) : o153732 z = 1 := by
  have := congrArg o153732 hz
  rw [size_pow, val_neg4, size_one4] at this
  exact (pow_eq_one_iff_of_nonneg (val_nonneg2 z) (by norm_num)).1 this

theorem fourth_root_two_size_bounds (C : CurveData K t) {al : A} (ha : al ^ 4 = 2) : o153732 al ^ 4 = 1 / 2 ∧ 0 < o153732 al ∧ 1 / 2 < o153732 al ^ 2 := by
  have hFrame6 : o153732 al ^ 4 = 1 / 2 := by rw [← size_pow, ha, C.nu_two2]
  have s0 : 0 < o153732 al := by
    rcases (val_nonneg2 al).lt_or_eq with h | h
    · exact h
    · rw [← h] at hFrame6; norm_num at hFrame6
  have s1 := size_le_one al
  refine ⟨hFrame6, s0, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (o153732 al), mul_nonneg (sq_nonneg (o153732 al)) (sub_nonneg.2 h)]

theorem reduce_x_z_of_small_differences (C : CurveData K t) (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1) (R : ReductionSystem K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

theorem small_errors_eq_zero (C : CurveData K t) {hOneLeZ2 topGram al hPowLe14 IsGoodPlace2 : A} (c1 : IsConstant hOneLeZ2) (c2 : IsConstant topGram) (hAgreement2 : IsConstant al)
    (h1 : hOneLeZ2 ^ 8 = -1) (h2 : topGram ^ 8 = -1) (ha : al ^ 4 = 2) (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1)
    (e1 : hPowLe14 = C.x ^ 2 + (hOneLeZ2 * T) ^ 2 - al * (C.z * topGram)) (e2 : IsGoodPlace2 = C.z ^ 2 + topGram ^ 2 - al * (C.x * (hOneLeZ2 * T)))
    (b1 : o153732 hPowLe14 < o153732 (2 * al)) (b2 : o153732 IsGoodPlace2 < o153732 (2 * al)) : hPowLe14 = 0 ∧ IsGoodPlace2 = 0 := by
  have chainAction := C.chainAction
  have mappedLift := C.mappedLift
  have g1 : HasLevel 2 hPowLe14 := by rw [e1]; gg
  have g2 : HasLevel 2 IsGoodPlace2 := by rw [e2]; gg
  have e := quartic_defects_eq_of_octic C.x T C.z hOneLeZ2 topGram al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨hFrame6, s0, hSqrtLe4⟩ := fourth_root_two_size_bounds C ha
  have hDoubleSize : o153732 (2 * al) = o153732 al / 2 := by rw [(IsConstant.ofNat_mem2 2).size_mul3, C.nu_two2]; ring
  by_contra hNonzero
  obtain ⟨π, hProduct13, hπ⟩ := exists_constant_max_size hPowLe14 IsGoodPlace2
  have hp : 0 < o153732 π := by
    rw [hπ]
    by_cases hFirstProduct : hPowLe14 = 0
    · exact (size_pos_of_ne_zero fun hSecondProduct => hNonzero ⟨hFirstProduct, hSecondProduct⟩).trans_le (le_max_right _ _)
    · exact (size_pos_of_ne_zero hFirstProduct).trans_le (le_max_left _ _)
  have hPiNeZero3 : π ≠ 0 := ne_zero_of_size_pos hp
  have hm : o153732 π < o153732 al / 2 := by rw [hπ, ← hDoubleSize]; exact max_lt b1 b2
  obtain ⟨hFirstProduct, coordinate_eq_one_of_equiv, -, hRescale5⟩ := hProduct13.exists_factor_of_le ((le_max_left _ _).trans_eq hπ.symm : o153732 hPowLe14 ≤ o153732 π)
  obtain ⟨hSecondProduct, pairedWordEquiv, -, hqAux19⟩ := hProduct13.exists_factor_of_le ((le_max_right _ _).trans_eq hπ.symm : o153732 IsGoodPlace2 ≤ o153732 π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * topGram) ^ 3 * hFirstProduct - (C.x * (hOneLeZ2 * T)) ^ 3 * hSecondProduct) =
      -((2 ^ 3 * al * π) * ((C.x * (hOneLeZ2 * T)) * (C.z * topGram) ^ 2 * hSecondProduct - (C.z * topGram) * (C.x * (hOneLeZ2 * T)) ^ 2 * hFirstProduct) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * topGram) ^ 2 * hFirstProduct ^ 2 - (C.x * (hOneLeZ2 * T)) ^ 2 * hSecondProduct ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * topGram) ^ 2 * hSecondProduct ^ 2 - (C.x * (hOneLeZ2 * T)) ^ 2 * hFirstProduct ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * topGram) * hFirstProduct ^ 3 - (C.x * (hOneLeZ2 * T)) * hSecondProduct ^ 3) +
        π ^ 4 * (hFirstProduct ^ 4 - hSecondProduct ^ 4)) := by
    rw [coordinate_eq_one_of_equiv, pairedWordEquiv] at e
    unfold shiftedQuarticDifference at e
    linear_combination e
  have hcFour : IsConstant (2 ^ 2 * al ^ 3 * π) := (((IsConstant.ofNat_mem2 2).pow 2).mul (hAgreement2.pow 3)).mul hProduct13
  have slotLabels : o153732 (2 ^ 2 * al ^ 3 * π) = o153732 al ^ 3 * o153732 π / 4 := by
    rw [(((IsConstant.ofNat_mem2 2).pow 2).mul (hAgreement2.pow 3)).size_mul3, ((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]; ring
  have t1 : ∀ g, o153732 ((2 ^ 3 * al * π) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [(((IsConstant.ofNat_mem2 2).pow 3).mul hAgreement2).size_mul3, ((IsConstant.ofNat_mem2 2).pow 3).size_mul3, size_pow, C.nu_two2]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 hSqrtLe4)]
  have t2 : ∀ g, o153732 ((2 * al ^ 2 * π ^ 2) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [((IsConstant.ofNat_mem2 2).mul (hAgreement2.pow 2)).size_mul3, (IsConstant.ofNat_mem2 2).size_mul3, size_pow, size_pow, C.nu_two2]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < o153732 al - 2 * o153732 π)]
  have hEstimate13 : ∀ g, o153732 ((2 ^ 2 * π ^ 2) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
    have : o153732 π < o153732 al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 hSqrtLe4)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have zilber_pink_of_orthogonal_to_both : ∀ g, o153732 ((2 ^ 2 * al * π ^ 3) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [(((IsConstant.ofNat_mem2 2).pow 2).mul hAgreement2).size_mul3, ((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < o153732 al - o153732 π)
      (by linarith : (0 : ℝ) < o153732 al + o153732 π))]
  have all_statements_of_orthogonal_to_both : ∀ g, o153732 (π ^ 4 * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [size_pow]
    have hd : (0 : ℝ) < o153732 al / 2 - o153732 π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : o153732 ((C.z * topGram) ^ 3 * hFirstProduct - (C.x * (hOneLeZ2 * T)) ^ 3 * hSecondProduct) < 1 := by
    refine hcFour.hSteps ?_
    rw [key, val_neg4, slotLabels]
    exact size_add_lt (size_add_lt (size_add_lt (size_add_lt (t1 _) (t2 _)) (hEstimate13 _)) (zilber_pink_of_orthogonal_to_both _)) (all_statements_of_orthogonal_to_both _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, hFirstProduct), (2, hSecondProduct)] ⟨hRescale5 2 g1, hqAux19 2 g2⟩
  have queryKey : ∀ v, R.ρ v hFirstProduct = 0 ∧ R.ρ v hSecondProduct = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, hSplit5⟩ := reduce_x_z_of_small_differences C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, hSplit5, one_mul] at e0
    have n1 : R.ρ v hOneLeZ2 ≠ 0 := R.nz c1 (size_eq_one_of_pow_eight_eq_neg_one h1) v
    have nu_two2 : R.ρ v topGram ≠ 0 := R.nz c2 (size_eq_one_of_pow_eight_eq_neg_one h2) v
    have hK6 := CharTwoValuedField.zero18 (y := R.ρ v topGram ^ 3 * R.ρ v hFirstProduct) (x := R.ρ v hOneLeZ2 ^ 3 * R.ρ v hSecondProduct) (R.reduced_theta_diff_mem_constants v) (CharTwoValuedField.hAdjoinTop5 6)
      ((CharTwoValuedField.H.constant_mem (pow_mem (ReductionSystem.constant_mem (R := R) c1 v) 3)).mul (r2.1 v))
      ((CharTwoValuedField.H.constant_mem (pow_mem (ReductionSystem.constant_mem (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have k2 : R.ρ v hSecondProduct = 0 := (mul_eq_zero.1 hK6).resolve_left (pow_ne_zero 3 n1)
    rw [k2, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 nu_two2), k2⟩
  have l1 : o153732 hPowLe14 < o153732 π := by rw [coordinate_eq_one_of_equiv]; exact hProduct13.val_mul_lt_of_lt_one hPiNeZero3 ((R.ker hFirstProduct).2 fun v => (queryKey v).1)
  have exists_square_decomposition_of_fourth_pow : o153732 IsGoodPlace2 < o153732 π := by rw [pairedWordEquiv]; exact hProduct13.val_mul_lt_of_lt_one hPiNeZero3 ((R.ker hSecondProduct).2 fun v => (queryKey v).2)
  have := max_lt l1 exists_square_decomposition_of_fourth_pow
  rw [← hπ] at this
  exact lt_irrefl _ this

theorem twisted_products_size_eq_one (C : CurveData K t) {hOneLeZ2 topGram : A} (c1 : IsConstant hOneLeZ2) (c2 : IsConstant topGram) (h1 : hOneLeZ2 ^ 8 = -1) (h2 : topGram ^ 8 = -1)
    (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1) :
    o153732 (C.z * topGram) = 1 ∧ o153732 (C.x * (hOneLeZ2 * T)) = 1 := by
  constructor
  · have := C.nu_mul_eq_of_residues_ne_zero (u := C.z * topGram) (g := 1) fun R v => by
      rw [map_mul, (reduce_x_z_of_small_differences C hx hz R v).2, one_mul]; exact R.nz c2 (size_eq_one_of_pow_eight_eq_neg_one h2) v
    simpa [size_one4] using this
  · have := C.nu_mul_eq_of_residues_ne_zero (u := C.x * (hOneLeZ2 * T)) (g := 1) fun R v => by
      rw [map_mul, map_mul, (reduce_x_z_of_small_differences C hx hz R v).1]
      exact mul_ne_zero (CharTwoValuedField.t_ne_zero (R.reduced_theta_diff_mem_constants v)) (mul_ne_zero (R.nz c1 (size_eq_one_of_pow_eight_eq_neg_one h1) v) (CharTwoValuedField.t_ne_zero (R.reduced_theta_diff_mem_constants v)))
    simpa [size_one4] using this

theorem rescale_constant_multiple_approx {π Q e w : A} (hProduct13 : IsConstant π) (ce : IsConstant e) (hw : o153732 w = 1) (hQ : o153732 Q ≤ o153732 π)
    (h : o153732 (Q - e * w) < o153732 π) : ∃ q f, Q = π * q ∧ e = π * f ∧ IsConstant f ∧ o153732 (q - f * w) < 1 := by
  have he : o153732 e ≤ o153732 π := by
    have : o153732 (e * w) ≤ o153732 π := by
      have := size_sub_le2 hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.size_mul3, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := hProduct13.exists_factor_of_le he
  obtain ⟨q, rfl, -, -⟩ := hProduct13.exists_factor_of_le hQ
  refine ⟨q, f, rfl, rfl, cf ce, hProduct13.hSteps ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem quartic_error_terms_lt_main {s m : ℝ} (s0 : 0 < s) (hSqrtLe4 : 1 / 2 < s ^ 2) (hFrame6 : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (hOff2 : 2 * s * m < 1) (m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 hSqrtLe4)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have hTwoM : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

theorem exists_exact_twisted_quadratics (C : CurveData K t) {hOneLeZ2 topGram al e1 e2 : A} (c1 : IsConstant hOneLeZ2) (c2 : IsConstant topGram) (hAgreement2 : IsConstant al) (hEOne3 : IsConstant e1)
    (hComm6 : IsConstant e2) (h1 : hOneLeZ2 ^ 8 = -1) (h2 : topGram ^ 8 = -1) (ha : al ^ 4 = 2) (hx : o153732 (C.x - T) < 1)
    (hz : o153732 (C.z - 1) < 1) (b1 : o153732 (al * e1) < o153732 (2 : A)) (b2 : o153732 (al * e2) < o153732 (2 : A))
    (r1 : o153732 (C.x ^ 2 + (hOneLeZ2 * T) ^ 2 - al * (C.z * topGram) - e1 * (C.z * topGram)) < o153732 (2 * al))
    (r2 : o153732 (C.z ^ 2 + topGram ^ 2 - al * (C.x * (hOneLeZ2 * T)) - e2 * (C.x * (hOneLeZ2 * T))) < o153732 (2 * al)) :
    ∃ hWidthBound two_mul_dist_le_of_geodesics : A, IsConstant hWidthBound ∧ IsConstant two_mul_dist_le_of_geodesics ∧ hWidthBound ^ 8 = -1 ∧ two_mul_dist_le_of_geodesics ^ 8 = -1 ∧ C.x ^ 2 + (hWidthBound * T) ^ 2 - al * (C.z * two_mul_dist_le_of_geodesics) = 0 ∧
      C.z ^ 2 + two_mul_dist_le_of_geodesics ^ 2 - al * (C.x * (hWidthBound * T)) = 0 := by
  have chainAction := C.chainAction
  have mappedLift := C.mappedLift
  obtain ⟨hFrame6, s0, hSqrtLe4⟩ := fourth_root_two_size_bounds C ha
  have hDoubleSize : o153732 (2 * al) = o153732 al / 2 := by rw [(IsConstant.ofNat_mem2 2).size_mul3, C.nu_two2]; ring
  have hDoubleCancels : IsConstant (2 * al) := (IsConstant.ofNat_mem2 2).mul hAgreement2
  have s1 : o153732 al < 1 := by nlinarith [size_le_one al]
  obtain ⟨hWLeN3, hUControl⟩ := twisted_products_size_eq_one C c1 c2 h1 h2 hx hz
  set hPowLe14 := C.x ^ 2 + (hOneLeZ2 * T) ^ 2 - al * (C.z * topGram) with hFirstRelation3
  set IsGoodPlace2 := C.z ^ 2 + topGram ^ 2 - al * (C.x * (hOneLeZ2 * T)) with hSecondRelation3
  have g1 : HasLevel 2 hPowLe14 := by rw [hFirstRelation3]; gg
  have g2 : HasLevel 2 IsGoodPlace2 := by rw [hSecondRelation3]; gg
  have e := quartic_defects_eq_of_octic C.x T C.z hOneLeZ2 topGram al C.eq h1 h2 ha
  rw [← hFirstRelation3, ← hSecondRelation3] at e
  have hEOneBound2 : o153732 e1 < 1 / (2 * o153732 al) := by
    rw [hAgreement2.size_mul3, C.nu_two2] at b1; rw [lt_div_iff₀ (by positivity)]; linarith
  have hETwoBound2 : o153732 e2 < 1 / (2 * o153732 al) := by
    rw [hAgreement2.size_mul3, C.nu_two2] at b2; rw [lt_div_iff₀ (by positivity)]; linarith
  have hqLower : o153732 hPowLe14 < 1 / (2 * o153732 al) := by
    have : o153732 (e1 * (C.z * topGram)) < 1 / (2 * o153732 al) := by rw [hEOne3.size_mul3, hWLeN3, mul_one]; exact hEOneBound2
    have hh := size_add_lt (r1.trans_le (by rw [hDoubleSize]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have hTwoLe7 : o153732 IsGoodPlace2 < 1 / (2 * o153732 al) := by
    have : o153732 (e2 * (C.x * (hOneLeZ2 * T))) < 1 / (2 * o153732 al) := by rw [hComm6.size_mul3, hUControl, mul_one]; exact hETwoBound2
    have hh := size_add_lt (r2.trans_le (by rw [hDoubleSize]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (o153732 hPowLe14) (o153732 IsGoodPlace2)) (o153732 (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := small_errors_eq_zero C c1 c2 hAgreement2 h1 h2 ha hx hz hFirstRelation3 hSecondRelation3 ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨hOneLeZ2, topGram, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨hFirstProduct, f1, coordinate_eq_one_of_equiv, -, hFirstApprox, d1⟩ := rescale_constant_multiple_approx hDoubleCancels hEOne3 hWLeN3 ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨hSecondProduct, f2, pairedWordEquiv, -, hSecondApprox, d2⟩ := rescale_constant_multiple_approx hDoubleCancels hComm6 hUControl ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : A) ^ 4 * (((C.z * topGram) ^ 2 * hFirstProduct * (C.z * topGram + hFirstProduct) - (C.x * (hOneLeZ2 * T)) ^ 2 * hSecondProduct * (C.x * (hOneLeZ2 * T) + hSecondProduct)) +
        (2 * (hFirstProduct ^ 4 - hSecondProduct ^ 4) + 2 ^ 2 * ((C.z * topGram) * hFirstProduct ^ 3 - (C.x * (hOneLeZ2 * T)) * hSecondProduct ^ 3) +
          2 * ((C.z * topGram) ^ 2 * hFirstProduct ^ 2 - (C.x * (hOneLeZ2 * T)) ^ 2 * hSecondProduct ^ 2) -
          al ^ 2 * ((C.x * (hOneLeZ2 * T)) ^ 2 * hFirstProduct ^ 2 - (C.z * topGram) ^ 2 * hSecondProduct ^ 2) -
          al ^ 2 * ((C.z * topGram) * (C.x * (hOneLeZ2 * T)) ^ 2 * hFirstProduct - (C.x * (hOneLeZ2 * T)) * (C.z * topGram) ^ 2 * hSecondProduct))) = 0 := by
      rw [coordinate_eq_one_of_equiv, pairedWordEquiv] at e
      unfold shiftedQuarticDifference at e
      linear_combination e - (16 * (hFirstProduct ^ 4 - hSecondProduct ^ 4) + 32 * ((C.z * topGram) * hFirstProduct ^ 3 - (C.x * (hOneLeZ2 * T)) * hSecondProduct ^ 3) +
        24 * ((C.z * topGram) ^ 2 * hFirstProduct ^ 2 - (C.x * (hOneLeZ2 * T)) ^ 2 * hSecondProduct ^ 2) +
        8 * ((C.z * topGram) ^ 3 * hFirstProduct - (C.x * (hOneLeZ2 * T)) ^ 3 * hSecondProduct)) * ha
    have hKey7 := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.two_ne_zero2)
    have scaleChain : ∀ g : A, o153732 (2 * g) < 1 := fun g => (size_mul_le_left _ _).trans_lt (by rw [C.nu_two2]; norm_num)
    have hBoundLtOne : ∀ g : A, o153732 (2 ^ 2 * g) < 1 := fun g => (size_mul_le_left _ _).trans_lt (by rw [size_pow, C.nu_two2]; norm_num)
    have hSquareMulSmall : ∀ g : A, o153732 (al ^ 2 * g) < 1 := fun g => (size_mul_le_left _ _).trans_lt (by
      rw [size_pow]; nlinarith [val_nonneg2 al])
    have hw : o153732 ((C.z * topGram) ^ 2 * hFirstProduct * (C.z * topGram + hFirstProduct) - (C.x * (hOneLeZ2 * T)) ^ 2 * hSecondProduct * (C.x * (hOneLeZ2 * T) + hSecondProduct)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left hKey7, val_neg4]
      exact size_sub_lt (size_sub_lt (size_add_lt (size_add_lt (scaleChain _) (hBoundLtOne _)) (scaleChain _)) (hSquareMulSmall _)) (hSquareMulSmall _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have e1_2 := R.z d1 v
    have hGramEq2 := R.z d2 v
    obtain ⟨ex, hSplit5⟩ := reduce_x_z_of_small_differences C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, hSplit5, one_mul] at e0 e1_2 hGramEq2
    rw [sub_eq_zero.1 e1_2, sub_eq_zero.1 hGramEq2] at e0
    have n1 : R.ρ v hOneLeZ2 ≠ 0 := R.nz c1 (size_eq_one_of_pow_eight_eq_neg_one h1) v
    have nu_two2 : R.ρ v topGram ≠ 0 := R.nz c2 (size_eq_one_of_pow_eight_eq_neg_one h2) v
    have hK6 := CharTwoValuedField.zero18 (y := R.ρ v topGram ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v hOneLeZ2 ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.reduced_theta_diff_mem_constants v) (CharTwoValuedField.hAdjoinTop5 8)
      (CharTwoValuedField.H.constant_mem (mul_mem (pow_mem (ReductionSystem.constant_mem (R := R) c1 v) 4) (mul_mem (ReductionSystem.constant_mem (R := R) hSecondApprox v)
        (add_mem (one_mem _) (ReductionSystem.constant_mem (R := R) hSecondApprox v)))))
      (CharTwoValuedField.H.constant_mem (mul_mem (pow_mem (ReductionSystem.constant_mem (R := R) c2 v) 4) (mul_mem (ReductionSystem.constant_mem (R := R) hFirstApprox v)
        (add_mem (one_mem _) (ReductionSystem.constant_mem (R := R) hFirstApprox v))))) (by linear_combination e0) (by norm_num)
    have k2 := (mul_eq_zero.1 hK6).resolve_left (pow_ne_zero 4 n1)
    have k1_2 : R.ρ v topGram ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v hOneLeZ2 ^ 4 * k2
    have k1' := (mul_eq_zero.1 k1_2).resolve_left (pow_ne_zero 4 nu_two2)
    have ch : ∀ f q w : A, IsConstant f → o153732 (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        o153732 q < 1 ∨ o153732 (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have binaryEquiv : o153732 f < 1 := R.size_lt_one f cf v k
        have := size_add_lt d ((size_mul_le_left f w).trans_lt binaryEquiv)
        rwa [sub_add_cancel] at this
      · right
        have binaryEquiv : o153732 (1 + f) < 1 := R.size_lt_one (1 + f) (IsConstant.one2.add cf) v (by rw [map_add, map_one]; exact k)
        have := size_add_lt d ((size_mul_le_left (1 + f) w).trans_lt binaryEquiv)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have hNegEighthRoot : ∀ {z : A}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨two_mul_dist_le_of_geodesics, counting_curve_of_paired_locus, hWeightAux4, pow_le_two_pow_cube, hAuxLe3⟩ : ∃ two_mul_dist_le_of_geodesics : A, IsConstant two_mul_dist_le_of_geodesics ∧ two_mul_dist_le_of_geodesics ^ 8 = -1 ∧ two_mul_dist_le_of_geodesics ^ 2 = topGram ^ 2 ∧
        o153732 (C.x ^ 2 + (hOneLeZ2 * T) ^ 2 - al * (C.z * two_mul_dist_le_of_geodesics)) < o153732 (2 * al) := by
      rcases ch _ _ _ hFirstApprox d1 k1' with h | h
      · exact ⟨topGram, c2, h2, rfl, by rw [← hFirstRelation3, coordinate_eq_one_of_equiv]; exact hDoubleCancels.val_mul_lt_of_lt_one (ne_zero_of_size_pos (by rw [hDoubleSize]; linarith)) h⟩
      · refine ⟨-topGram, c2.neg_mem2, hNegEighthRoot h2, neg_sq topGram, ?_⟩
        rw [show C.x ^ 2 + (hOneLeZ2 * T) ^ 2 - al * (C.z * -topGram) = hPowLe14 + 2 * al * (C.z * topGram) by rw [hFirstRelation3]; ring, coordinate_eq_one_of_equiv,
          show 2 * al * hFirstProduct + 2 * al * (C.z * topGram) = 2 * al * (hFirstProduct + C.z * topGram) by ring]
        exact hDoubleCancels.val_mul_lt_of_lt_one (ne_zero_of_size_pos (by rw [hDoubleSize]; linarith)) h
    obtain ⟨hWidthBound, counting_curve_of_bounded_locus, hw1, card_self_prod_le_E_one, hRLower4⟩ : ∃ hWidthBound : A, IsConstant hWidthBound ∧ hWidthBound ^ 8 = -1 ∧ hWidthBound ^ 2 = hOneLeZ2 ^ 2 ∧
        o153732 (C.z ^ 2 + topGram ^ 2 - al * (C.x * (hWidthBound * T))) < o153732 (2 * al) := by
      rcases ch _ _ _ hSecondApprox d2 k2 with h | h
      · exact ⟨hOneLeZ2, c1, h1, rfl, by rw [← hSecondRelation3, pairedWordEquiv]; exact hDoubleCancels.val_mul_lt_of_lt_one (ne_zero_of_size_pos (by rw [hDoubleSize]; linarith)) h⟩
      · refine ⟨-hOneLeZ2, c1.neg_mem2, hNegEighthRoot h1, neg_sq hOneLeZ2, ?_⟩
        rw [show C.z ^ 2 + topGram ^ 2 - al * (C.x * (-hOneLeZ2 * T)) = IsGoodPlace2 + 2 * al * (C.x * (hOneLeZ2 * T)) by rw [hSecondRelation3]; ring, pairedWordEquiv,
          show 2 * al * hSecondProduct + 2 * al * (C.x * (hOneLeZ2 * T)) = 2 * al * (hSecondProduct + C.x * (hOneLeZ2 * T)) by ring]
        exact hDoubleCancels.val_mul_lt_of_lt_one (ne_zero_of_size_pos (by rw [hDoubleSize]; linarith)) h
    have s1' : (hWidthBound * T) ^ 2 = (hOneLeZ2 * T) ^ 2 := by rw [mul_pow, mul_pow, card_self_prod_le_E_one]
    obtain ⟨a1, a2⟩ := small_errors_eq_zero C counting_curve_of_bounded_locus counting_curve_of_paired_locus hAgreement2 hw1 hWeightAux4 ha hx hz rfl rfl (by rw [s1']; exact hAuxLe3)
      (by rw [pow_le_two_pow_cube]; exact hRLower4)
    exact ⟨hWidthBound, two_mul_dist_le_of_geodesics, counting_curve_of_bounded_locus, counting_curve_of_paired_locus, hw1, hWeightAux4, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, hProduct13, hπ⟩ := exists_constant_max_size hPowLe14 IsGoodPlace2
    have hp : o153732 (2 * al) < o153732 π := hπ ▸ hM
    have hp0 : 0 < o153732 π := (val_nonneg2 _).trans_lt hp
    have hPiNeZero3 : π ≠ 0 := ne_zero_of_size_pos hp0
    have hm1 : o153732 π < 1 / (2 * o153732 al) := by rw [hπ]; exact max_lt hqLower hTwoLe7
    rw [hDoubleSize] at hp
    have hOff2 : 2 * o153732 al * o153732 π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨hFirstProduct, f1, coordinate_eq_one_of_equiv, -, hFirstApprox, d1⟩ := rescale_constant_multiple_approx hProduct13 hEOne3 hWLeN3 ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [hDoubleSize]; exact hp))
    obtain ⟨hSecondProduct, f2, pairedWordEquiv, -, hSecondApprox, d2⟩ := rescale_constant_multiple_approx hProduct13 hComm6 hUControl ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [hDoubleSize]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * topGram) ^ 2 * hFirstProduct ^ 2 - (C.x * (hOneLeZ2 * T)) ^ 2 * hSecondProduct ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * topGram) ^ 3 * hFirstProduct - (C.x * (hOneLeZ2 * T)) ^ 3 * hSecondProduct) +
          (2 ^ 3 * al * π) * ((C.x * (hOneLeZ2 * T)) * (C.z * topGram) ^ 2 * hSecondProduct - (C.z * topGram) * (C.x * (hOneLeZ2 * T)) ^ 2 * hFirstProduct) +
          (2 ^ 2 * π ^ 2) * ((C.z * topGram) ^ 2 * hSecondProduct ^ 2 - (C.x * (hOneLeZ2 * T)) ^ 2 * hFirstProduct ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * topGram) * hFirstProduct ^ 3 - (C.x * (hOneLeZ2 * T)) * hSecondProduct ^ 3) + π ^ 4 * (hFirstProduct ^ 4 - hSecondProduct ^ 4)) := by
      rw [coordinate_eq_one_of_equiv, pairedWordEquiv] at e
      unfold shiftedQuarticDifference at e
      linear_combination e
    have hSixAux : IsConstant (2 * al ^ 2 * π ^ 2) := ((IsConstant.ofNat_mem2 2).mul (hAgreement2.pow 2)).mul (hProduct13.pow 2)
    have hPowerLower2 : o153732 (2 * al ^ 2 * π ^ 2) = o153732 al ^ 2 * o153732 π ^ 2 / 2 := by
      rw [((IsConstant.ofNat_mem2 2).mul (hAgreement2.pow 2)).size_mul3, (IsConstant.ofNat_mem2 2).size_mul3, size_pow, size_pow, C.nu_two2]; ring
    have u1 : ∀ g, o153732 ((2 ^ 2 * al ^ 3 * π) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [(((IsConstant.ofNat_mem2 2).pow 2).mul (hAgreement2.pow 3)).size_mul3, ((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
      linarith only [(quartic_error_terms_lt_main s0 hSqrtLe4 hFrame6 hp hOff2 (size_le_one π)).1]
    have hLeMul3 : ∀ g, o153732 ((2 ^ 3 * al * π) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [(((IsConstant.ofNat_mem2 2).pow 3).mul hAgreement2).size_mul3, ((IsConstant.ofNat_mem2 2).pow 3).size_mul3, size_pow, C.nu_two2]
      linarith only [(quartic_error_terms_lt_main s0 hSqrtLe4 hFrame6 hp hOff2 (size_le_one π)).2.1]
    have hLeU : ∀ g, o153732 ((2 ^ 2 * π ^ 2) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
      linarith only [(quartic_error_terms_lt_main s0 hSqrtLe4 hFrame6 hp hOff2 (size_le_one π)).2.2.1]
    have u4 : ∀ g, o153732 ((2 ^ 2 * al * π ^ 3) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [(((IsConstant.ofNat_mem2 2).pow 2).mul hAgreement2).size_mul3, ((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
      linarith only [(quartic_error_terms_lt_main s0 hSqrtLe4 hFrame6 hp hOff2 (size_le_one π)).2.2.2.1]
    have hComparison : ∀ g, o153732 (π ^ 4 * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [size_pow]
      linarith only [(quartic_error_terms_lt_main s0 hSqrtLe4 hFrame6 hp hOff2 (size_le_one π)).2.2.2.2]
    have hw : o153732 (3 * ((C.z * topGram) ^ 2 * hFirstProduct ^ 2 - (C.x * (hOneLeZ2 * T)) ^ 2 * hSecondProduct ^ 2)) < 1 := by
      refine hSixAux.hSteps ?_
      rw [key, val_neg4, hPowerLower2]
      exact size_add_lt (size_add_lt (size_add_lt (size_add_lt (u1 _) (hLeMul3 _)) (hLeU _)) (u4 _)) (hComparison _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have e1_2 := R.z d1 v
    have hGramEq2 := R.z d2 v
    have hRhoTwoZero : R.ρ v (2 : A) = 0 := R.z (by rw [C.nu_two2]; norm_num) v
    have hImageEq2 : R.ρ v (3 : A) = 1 := by
      rw [show (3 : A) = 1 + 2 by norm_num, map_add, map_one, hRhoTwoZero, add_zero]
    obtain ⟨ex, hSplit5⟩ := reduce_x_z_of_small_differences C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, hSplit5, one_mul, hImageEq2] at e0 e1_2 hGramEq2
    rw [sub_eq_zero.1 e1_2, sub_eq_zero.1 hGramEq2] at e0
    have e3 := (R.G v).eq_of_sq_eq (x := R.ρ v topGram * (R.ρ v f1 * R.ρ v topGram))
      (y := R.T v * (R.ρ v hOneLeZ2 * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v hOneLeZ2 * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v hOneLeZ2 ≠ 0 := R.nz c1 (size_eq_one_of_pow_eight_eq_neg_one h1) v
    have nu_two2 : R.ρ v topGram ≠ 0 := R.nz c2 (size_eq_one_of_pow_eight_eq_neg_one h2) v
    have hK6 := CharTwoValuedField.zero18 (y := R.ρ v topGram ^ 2 * R.ρ v f1) (x := R.ρ v hOneLeZ2 ^ 2 * R.ρ v f2) (R.reduced_theta_diff_mem_constants v) (CharTwoValuedField.hAdjoinTop5 4)
      (CharTwoValuedField.H.constant_mem (mul_mem (pow_mem (ReductionSystem.constant_mem (R := R) c1 v) 2) (ReductionSystem.constant_mem (R := R) hSecondApprox v)))
      (CharTwoValuedField.H.constant_mem (mul_mem (pow_mem (ReductionSystem.constant_mem (R := R) c2 v) 2) (ReductionSystem.constant_mem (R := R) hFirstApprox v))) (by linear_combination e3)
      (by norm_num)
    have k2 := (mul_eq_zero.1 hK6).resolve_left (pow_ne_zero 2 n1)
    have k1_2 : R.ρ v topGram ^ 2 * R.ρ v f1 = 0 := by linear_combination e3 + (R.T v) ^ 4 * R.ρ v hOneLeZ2 ^ 2 * k2
    have k1' := (mul_eq_zero.1 k1_2).resolve_left (pow_ne_zero 2 nu_two2)
    have l1 : o153732 hFirstProduct < 1 := by
      have := size_add_lt d1 ((size_mul_le_left f1 (C.z * topGram)).trans_lt (R.size_lt_one f1 hFirstApprox v k1'))
      rwa [sub_add_cancel] at this
    have exists_square_decomposition_of_fourth_pow : o153732 hSecondProduct < 1 := by
      have := size_add_lt d2 ((size_mul_le_left f2 (C.x * (hOneLeZ2 * T))).trans_lt (R.size_lt_one f2 hSecondApprox v k2))
      rwa [sub_add_cancel] at this
    have m1 : o153732 hPowLe14 < o153732 π := by rw [coordinate_eq_one_of_equiv]; exact hProduct13.val_mul_lt_of_lt_one hPiNeZero3 l1
    have rho_inv_mul_rho : o153732 IsGoodPlace2 < o153732 π := by rw [pairedWordEquiv]; exact hProduct13.val_mul_lt_of_lt_one hPiNeZero3 exists_square_decomposition_of_fourth_pow
    have := max_lt m1 rho_inv_mul_rho
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end ArithmeticCore.GaussNorm
