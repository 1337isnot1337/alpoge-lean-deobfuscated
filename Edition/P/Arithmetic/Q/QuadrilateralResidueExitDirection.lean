/- Reading edition
Uses residue field identities and directional valuation estimates to find a direction
where one normalized ratio drops below one while a weighted fourth power remains at least
one.
-/

import P.Arithmetic.O.OrderEightIntegralityAndResidueExit

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples GaussNorm

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F} {S : DirectionalValuationSystem 2 K F D}
  {u θ η : Fin 4 → F} {q : S.Dir → F → F}
local notation "ι" => algebraMap K F
variable (E S u θ η q) in
structure ResidueExitData : Prop where
  pt : CoordinateFamily E u θ η S.projectedUnitValuation 1
  hz : S.projectedUnitValuation (1 ^ 7 * correctedDifferentialForm E u θ) ≤ S.projectedUnitValuation 8
  fr : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)
  hs : ∃ (s : Fin 4 → F) (k : Fin 4 → K), ∀ d i, s i * s i = θ i - θ 3 ∧
    2 * s i * S.δ d (s i) = η i - η 3 + 2 * ι (k i) ∧ ι (k i) ∈ S.projectedUnitValuation.valuationSubring
  hH : ∀ d, S.projectedUnitValuation (quadraticSymbol E (S.δ d) (q d) (normalizedRatio u 0) (normalizedRatio u 1)) < 1 ∧ S.projectedUnitValuation (quadraticSymbol E (S.δ d) (q d) (normalizedRatio u 1) (normalizedRatio u 2)) < 1
  height_bound_of_offdiag : ∀ i, ∃ c, θ i - θ 3 = ι c
  mv : ∃ i j, ∀ c, ¬ S.projectedUnitValuation (u j / u i - ι c) < 1
omit [CharZero F] in
theorem reduce_inv_mul_reduce_eq_one {x : F} (h : S.projectedUnitValuation x = 1) : residue3 S x⁻¹ * residue3 S x = 1 := by
  rw [← residue_mul5 (inv_mem_valuation_subring_of_eq_one h) h.le, inv_mul_cancel₀ fun z => by simp [z] at h, residue_one3]
omit [CharZero F] in
theorem ratio_product_permute (hu : ∀ i, u i ≠ 0) : ∀ m, normalizedRatio u 0 * normalizedRatio u 1 * normalizedRatio u 2 =
    normalizedRatio (permutePairs m u) 0 * normalizedRatio (permutePairs m u) 1 * normalizedRatio (permutePairs m u) 2 * normalizedRatio u (permutePairs m id 3) ^ 4 := by
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  refine fin_four_elim ?_ ?_ ?_ ?_ <;> simp only [permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, normalizedRatio, id] <;> field_simp
namespace ResidueExitData
variable (h : ResidueExitData E S u θ η q)
include h
omit [CharZero F] in
theorem reduced_theta_diff_mem_constants (i : Fin 4) (hi : i ≠ 3) : residue3 S (θ i - θ 3) ∈ constants5 S := by
  obtain ⟨c, e⟩ := h.height_bound_of_offdiag i
  exact ⟨c, e ▸ (h.pt.un i 3 hi).le, by rw [e]⟩
omit [CharZero F] in
theorem reduce_last_normalized_ratio_eq_one : residue3 S (normalizedRatio u 3) = 1 := by
  rw [normalizedRatio, neg_div, div_self (h.pt.ne 3), ← zero_sub, reduce_integer_sub (zero_mem _) (one_mem _), reduce_zero4, residue_one3]
  c2 (two_eq_zero2 (S := S)), (two_eq_zero2 (S := S))
omit [CharZero F] in
theorem affine_parameter_not_mem_constant_lift {z : ResidueField4 S} (hSplit5 : ∀ i, i ≠ 3 → residue3 S (θ i - θ 3) ≠ 0 ∧ residue3 S (normalizedRatio u i) = 1 + residue3 S (θ i - θ 3) * z) :
    z ∉ constants5 S := fun hz => by
  obtain ⟨i, j, mv⟩ := h.mv
  have u1 := (normalized_ratio_and_log_deriv_bounds h.pt).1
  have c : ∀ i, residue3 S (normalizedRatio u i) ∈ constants5 S := fun i => by
    rcases eq_or_ne i 3 with rfl | hi
    · rw [h.reduce_last_normalized_ratio_eq_one]; exact one_mem _
    · rw [(hSplit5 i hi).2]; exact add_mem (one_mem _) (mul_mem (h.reduced_theta_diff_mem_constants i hi) hz)
  obtain ⟨k, k1_2, k2⟩ := mul_mem (c j) (inv_mem (c i))
  rw [← eq_inv_of_mul_eq_one_left (reduce_inv_mul_reduce_eq_one (u1 i)), ← residue_mul5 (u1 j).le (inv_mem_valuation_subring_of_eq_one (u1 i))] at k2
  have := h.pt.ne i; have := h.pt.ne 3
  refine mv k ?_
  rw [show u j / u i = normalizedRatio u j * (normalizedRatio u i)⁻¹ by simp only [normalizedRatio]; field_simp]
  exact (residue_eq_iff_sub_lt_one (base_indicator_mul_le_one (u1 j).le (inv_mem_valuation_subring_of_eq_one (u1 i))) k1_2).1 k2.symm
theorem corrected_log_deriv_and_y_low_bounds {Y : Γ} (d : S.Dir) (h2 : S.projectedUnitValuation 2 ≤ Y) (hL : S.projectedUnitValuation (alternatingWronskianCombination E u θ η (S.δ d)) ≤ Y) :
    S.projectedUnitValuation (correctedLogDeriv E u θ η (S.δ d) 1) ≤ Y ∧ S.projectedUnitValuation (yLow E u θ η (S.δ d) - alternatingWronskianCombination E u θ η (S.δ d)) < Y := by
  have a : S.projectedUnitValuation (correctedLogDeriv E u θ η (S.δ d) 1) ≤ Y := le_of_not_gt fun c => by
    have p := zero_le'.trans_lt c
    have n : correctedLogDeriv E u θ η (S.δ d) 1 ≠ 0 := S.projectedUnitValuation.ne_zero_iff.1 p.ne'
    have scaleChain : ∀ {x}, S.projectedUnitValuation x ≤ Y → S.projectedUnitValuation (x * (correctedLogDeriv E u θ η (S.δ d) 1)⁻¹) < 1 := fun b => by
      rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ p]; exact b.trans_lt c
    obtain ⟨s, k, hs⟩ := h.hs
    obtain ⟨z, e0, hSplit5⟩ := exists_affine_reduction_parameter h.pt
    have := square_reduction_of_affine_relations (k := fun i => ι (k i)) (base_derivation_approximation S d) (base_quadratic_approximation S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 hSplit5 (scaleChain h2).le
      (scaleChain hL).le (by rw [mul_inv_cancel₀ n]; exact one_mem _)
    rw [reduce_eq_zero_of_lt_one (scaleChain h2), reduce_eq_zero_of_lt_one (scaleChain hL), mul_inv_cancel₀ n, residue_one3] at this
    exact pow_ne_zero 2 (mul_ne_zero (fun c : z = 0 => h.affine_parameter_not_mem_constant_lift hSplit5 (by rw [c]; exact zero_mem _)) (mul_ne_zero (mul_ne_zero (hSplit5 0 (by decide)).1
      (hSplit5 1 (by decide)).1) (hSplit5 2 (by decide)).1)) (by linear_combination -this)
  obtain ⟨r, hr, e, -⟩ := exists_minor_error_residue_square (η := η) (base_quadratic_approximation S d (h.fr d)) h.pt (by decide) (by decide) (h.hH d).1
  have b := S.projectedUnitValuation.map_add_le ((valuation_le_of_eq_mul_mem hr e).trans h2) ((valuation_le_of_eq_mul_mem ((normalized_ratio_and_log_deriv_bounds h.pt).2 0 (by decide)).2.1.le rfl).trans a)
  rw [sub_add_cancel, map_mul, h.pt.valuation_first_log_deriv_diff_eq_one, mul_one] at b
  obtain ⟨g, hg, eg⟩ := exists_mul_of_valuation_le h.pt.hgProfile
  refine ⟨a, (valuation_le_of_eq_mul_mem (y := 2 * correctedLogDeriv E u θ η (S.δ d) 0) (mul_mem (mul_mem (h.pt.valuation_log_deriv_wronskian_eq_one h.hz).le hg) h.pt.inv_seven_mem_valuation_subring)
    (by rw [yLow]; linear_combination logDerivWronskian E u * correctedLogDeriv E u θ η (S.δ d) 0 / 7 * eg)).trans_lt ?_⟩
  rw [map_mul]
  exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left
    ((zero_lt_iff.2 (S.projectedUnitValuation.ne_zero_iff.2 two_ne_zero)).trans_le h2) h.pt.two)
theorem halfSymbol (d : S.Dir) : S.w d (mixedLogDerivDet E u (S.δ d)) ≤ S.w d 2 := by
  obtain ⟨u1, hLeMul3⟩ := normalized_ratio_and_log_deriv_bounds h.pt
  have a : ∀ i, i ≠ 3 → S.w d (q d (normalizedRatio u i) / normalizedRatio u i ^ 2) ≤ 1 ∧ logDerivDiff E u i 3 ∈ (S.w d).valuationSubring := fun i hi => by
    obtain ⟨c, e⟩ := h.height_bound_of_offdiag i
    refine ⟨?_, (valuation_eq_of_base_sub_lt S d (((hLeMul3 i hi).1.trans_lt h.pt.two).trans_eq (h.pt.un i 3 hi).symm)).trans_le ?_⟩
    · rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 (h.pt.toDatum2.normalized_ratio_properties i))) 2)]
      exact (h.fr d).bound _
    · rw [e, direction_eq_base_on_constants, ← e]; exact (h.pt.un i 3 hi).le
  have H := direction_lt_of_base_lt S d valuation_order_one5 (h.hH d).1
  rw [quadraticSymbol, h.pt.toDatum2.log_deriv_normalized_ratio, h.pt.toDatum2.log_deriv_normalized_ratio] at H
  obtain ⟨a1, a2⟩ := a 0 (by decide)
  obtain ⟨a3, hMulLeftLe⟩ := a 1 (by decide)
  have := h.pt.toDatum2.normalized_ratio_properties 0; have := h.pt.toDatum2.normalized_ratio_properties 1
  refine valuation_le_of_eq_mul_mem (r := DiophantineExamples.halfSymbol E (S.δ d) (normalizedRatio u 0) (normalizedRatio u 1)) (mem_valuation_subring_of_sq_le_one ((congrArg (S.w d) (by ring)).trans_le
    ((S.w d).map_sub_le H.le (add_mem (s := (S.w d).valuationSubring) (add_mem (mul_mem a1 (pow_mem hMulLeftLe 2))
      (mul_mem a3 (pow_mem a2 2))) (mul_mem a2 hMulLeftLe))))) ?_
  simp only [mixedLogDerivDet, DiophantineExamples.halfSymbol, symbol, h.pt.toDatum2.hRankEq]
  field_simp
theorem exit (cm : HasAdaptedDerivativeParameter S ∅) {y : K} {L : F} (h2 : 2 * ι y ∈ S.projectedUnitValuation.valuationSubring) (hL : L ∈ S.projectedUnitValuation.valuationSubring)
    (h0 : S.projectedUnitValuation (2 * ι y) = 1 ∨ S.projectedUnitValuation L = 1) (hl : ∀ d, S.projectedUnitValuation (alternatingWronskianCombination E u θ η (S.δ d) * ι y - L) < 1)
    (hA : ∀ d, (∀ i, S.w d (normalizedRatio u i) = 1) → S.w d L ≤ 1 ∧ S.w d (correctedLogDeriv E u θ η (S.δ d) 1 * ι y) ≤ 1)
    (hP : ∀ d, ∃ j, S.w d (normalizedRatio u 0 * normalizedRatio u 1 * normalizedRatio u 2 * L ^ 4) ≤ S.w d (normalizedRatio u j) ^ 4) :
    ∃ d i, S.w d (normalizedRatio u i) < 1 ∧ (∀ j, S.w d (normalizedRatio u j) ≤ 1) ∧ 1 ≤ S.w d (normalizedRatio u 0 * normalizedRatio u 1 * normalizedRatio u 2 * L ^ 4) := by
  obtain ⟨u1, hLeMul3⟩ := normalized_ratio_and_log_deriv_bounds h.pt
  obtain ⟨s, k, hs⟩ := h.hs
  obtain ⟨z, e0, hSplit5⟩ := exists_affine_reduction_parameter h.pt
  have two := two_eq_zero2 (S := S)
  have normalized_ratio_properties : normalizedRatio u 0 ∈ S.projectedUnitValuation.valuationSubring := (u1 0).le
  have g1 : normalizedRatio u 1 ∈ S.projectedUnitValuation.valuationSubring := (u1 1).le
  have g2 : normalizedRatio u 2 ∈ S.projectedUnitValuation.valuationSubring := (u1 2).le
  have primes : normalizedRatio u 0 * normalizedRatio u 1 * normalizedRatio u 2 * L ^ 4 ∈ S.projectedUnitValuation.valuationSubring := by vr
  have modelPoint : ∀ d i, val d (residue3 S (normalizedRatio u i)) = S.w d (normalizedRatio u i) := fun d i => lowerUnit_reduce_eq d (u1 i)
  have c0 : residue3 S (θ 0 - θ 3) ∈ (toCharTwoValuedField cm).C := h.reduced_theta_diff_mem_constants 0 (by decide)
  have c1 : residue3 S (θ 1 - θ 3) ∈ (toCharTwoValuedField cm).C := h.reduced_theta_diff_mem_constants 1 (by decide)
  have finiteness_branch_of_auxiliary_results : residue3 S (θ 2 - θ 3) ∈ (toCharTwoValuedField cm).C := h.reduced_theta_diff_mem_constants 2 (by decide)
  have constantFamily2 : residue3 S (2 * ι y) ∈ (toCharTwoValuedField cm).C := ⟨2 * y, by rwa [map_mul, map_ofNat], by rw [map_mul, map_ofNat]⟩
  have replaceActivityBit : ∀ i, residue3 S (ι (k i)) ∈ (toCharTwoValuedField cm).C := fun i => by
    by_cases c : S.projectedUnitValuation (ι (k i)) ≤ 1
    exacts [⟨_, c, rfl⟩, by rw [residue3, dif_neg c]; exact zero_mem _]
  have weightGapBound : ∀ d j, S.w d (normalizedRatio u j) ≤ max 1 (val d z) := fun d j => by
    rw [← modelPoint]
    rcases eq_or_ne j 3 with rfl | hj
    · rw [h.reduce_last_normalized_ratio_eq_one, map_one]; exact le_max_left _ _
    · have c : residue3 S (θ j - θ 3) ∈ (toCharTwoValuedField cm).C := h.reduced_theta_diff_mem_constants j hj
      rw [(hSplit5 j hj).2, ← pow_one (max _ _)]
      exact (show (toCharTwoValuedField cm).H z 1 (1 + residue3 S (θ j - θ 3) * z) by hh) d
  have hBezout3 : residue3 S (logDerivWronskian E u)⁻¹ * (residue3 S (θ 0 - θ 3) * residue3 S (θ 1 - θ 3) * residue3 S (θ 2 - θ 3)) = 1 := by
    have one_le_I_one : logDerivDiff E u 1 3 ∈ S.projectedUnitValuation.valuationSubring := h.pt.valuation_first_log_deriv_diff_eq_one.le
    have three_le_two_pow_I_one : logDerivDiff E u 2 3 ∈ S.projectedUnitValuation.valuationSubring := h.pt.valuation_second_log_deriv_diff_eq_one.le
    have MonomialOrd : logDerivWronskian E u ∈ S.projectedUnitValuation.valuationSubring := (h.pt.valuation_log_deriv_wronskian_eq_one h.hz).le
    have a := reduce_eq_zero_of_lt_one ((h.pt.valuation_wronskian_error_le_two h.hz).trans_lt h.pt.two)
    rw [sub_neg_eq_add] at a
    simp (disch := vr) only [hMulCastLe, reduce_integer_sub, reduce_mul5, reduce_pow4, reduce_integer_two, reduce_zero4, residue_one3] at a
    rw [(hLeMul3 1 (by decide)).2.2, (hLeMul3 2 (by decide)).2.2] at a
    rw [e0]
    c2 two, reduce_inv_mul_reduce_eq_one (h.pt.valuation_log_deriv_wronskian_eq_one h.hz) + residue3 S (logDerivWronskian E u)⁻¹ * a
  have sampleDegrees := right_ne_zero_of_mul (hBezout3.trans_ne one_ne_zero)
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun a b c i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨d, i, valuation_second_log_deriv_diff_eq_one, b2⟩ := exists_linear_factor_exit_with_unit (G := toCharTwoValuedField cm) (P := residue3 S (normalizedRatio u 0 * normalizedRatio u 1 * normalizedRatio u 2 * L ^ 4))
    (t := ![residue3 S (θ 0 - θ 3), residue3 S (θ 1 - θ 3), residue3 S (θ 2 - θ 3)]) (h.affine_parameter_not_mem_constant_lift hSplit5)
    (three ⟨c0, (hSplit5 0 (by decide)).1⟩ ⟨c1, (hSplit5 1 (by decide)).1⟩ ⟨finiteness_branch_of_auxiliary_results, (hSplit5 2 (by decide)).1⟩) e0
    (pow_mem (mul_mem (mul_mem constantFamily2 (mul_mem (mul_mem c0 c1) finiteness_branch_of_auxiliary_results)) (add_mem (add_mem (replaceActivityBit 0) (replaceActivityBit 1)) (replaceActivityBit 2))) 4)
    (mul_mem (pow_mem constantFamily2 2) (pow_mem (mul_mem (mul_mem c0 c1) finiteness_branch_of_auxiliary_results) 3))
    (fun (d : S.Dir) => by
      obtain ⟨j, hj⟩ := hP d
      exact ((lowerUnit_reduce_le d primes).trans hj).trans (pow_le_pow_left' (weightGapBound d j) 4))
    (by
      by_cases c : residue3 S (2 * ι y) = 0
      · refine Or.inr ⟨by rw [c]; ring, fun c' => ((residue_eq_zero_iff6 primes).1 c').ne ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, u1, u1, u1, h0.resolve_left ((residue_eq_zero_iff6 h2).1 c).ne]; simp
      · exact Or.inl (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 3 sampleDegrees)))
    (fun (d : S.Dir) hd => by
      have hd' : val d z < 1 := hd
      have k1_2 : ∀ {x}, x ∈ (toCharTwoValuedField cm).C → x ∈ (val d).valuationSubring := fun c => (toCharTwoValuedField cm).const d _ c
      have un : ∀ i, S.w d (normalizedRatio u i) = 1 := fun i => by
        rw [← modelPoint]
        rcases eq_or_ne i 3 with rfl | hi
        · rw [h.reduce_last_normalized_ratio_eq_one, map_one]
        · rw [(hSplit5 i hi).2]
          refine Valuation.map_one_add_of_lt _ ?_
          rw [mul_comm, map_mul]; exact mul_lt_one_of_lt_of_le hd' (k1_2 (h.reduced_theta_diff_mem_constants i hi))
      have k2 : ∀ {x}, S.w d x ≤ 1 → residue3 S x ∈ (val d).valuationSubring := fun c => (lowerUnit_reduce_le d (base_le_of_direction_le S d valuation_order_one5 c)).trans c
      have unitCombination := S.projectedUnitValuation.map_add_le (hl d).le hL
      rw [sub_add_cancel] at unitCombination
      have sc := square_reduction_of_affine_relations (k := fun i => ι (k i)) (base_derivation_approximation S d) (base_quadratic_approximation S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 hSplit5 h2 unitCombination
        (base_le_of_direction_le S d valuation_order_one5 (hA d un).2)
      rw [(residue_eq_iff_sub_lt_one unitCombination hL).2 (hl d)] at sc
      have m1 := k2 (hA d un).1
      have rho_inv_mul_rho := k2 (hA d un).2
      have hBound2_2 := k2 (x := q d (normalizedRatio u 1) * (normalizedRatio u 1)⁻¹ ^ 2) (mul_mem (s := (S.w d).valuationSubring)
        (((h.fr d).bound _).trans (pow_le_one' (un 1).le 2)) (pow_mem (inv_mem_valuation_subring_of_eq_one (un 1)) 2))
      have hMul2 := k1_2 c1; have hStep := k1_2 finiteness_branch_of_auxiliary_results; have hKeyAux := k1_2 constantFamily2
      have hMemPow := k1_2 (replaceActivityBit 0); have hSecondBound3 := k1_2 (replaceActivityBit 1); have hProductEstimate4 := k1_2 (replaceActivityBit 2)
      have hMemSet : z ∈ (val d).valuationSubring := hd'.le
      have n1 := (hSplit5 1 (by decide)).1
      show val d _ ≤ val d z ^ 4
      rw [← map_pow, reduce_mul5 (by vr) (by vr), reduce_mul5 (by vr) g2, reduce_mul5 normalized_ratio_properties g1, reduce_pow4 hL]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(hSplit5 0 (by decide)).2, (hSplit5 1 (by decide)).2, (hSplit5 2 (by decide)).2] at sc ⊢
      rw [e0] at sc hBezout3 ⊢
      generalize residue3 S (θ 1 - θ 3) = t1, residue3 S (θ 2 - θ 3) = t2, residue3 S L = l, residue3 S (2 * ι y) = e, residue3 S (ι (k 0)) = hK6,
        residue3 S (ι (k 1)) = k1', residue3 S (ι (k 2)) = hSizeLower2, residue3 S (correctedLogDeriv E u θ η (S.δ d) 1 * ι y) = x,
        residue3 S (q d (normalizedRatio u 1) * (normalizedRatio u 1)⁻¹ ^ 2) = n, residue3 S (logDerivWronskian E u)⁻¹ = m at sc hBezout3 m1 rho_inv_mul_rho hBound2_2 hMul2 hStep hKeyAux hMemPow hSecondBound3 hProductEstimate4 n1 ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = ((t1 + t2) * t1 * t2) ^ 2 * (((t1 + t2) * t2) ^ 2 * (x ^ 2 + e ^ 2 * n) +
        e ^ 2 * ((t1 + t2) * t1 * t2 * t1 + (hK6 * (t1 + t2) + k1' * t1 + hSizeLower2 * t2) ^ 2)) := ⟨_, rfl⟩
      have hXMem10 : X ∈ (val d).valuationSubring := by rw [hX]; vr
      have s1 : ((1 + (t1 + t2) * z) * l) ^ 2 = z ^ 2 * X + e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 * z +
          (e * ((t1 + t2) * t1 * t2) * (hK6 + k1' + hSizeLower2)) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 n1) (by
        c2 two, ((t1 + t2) * t1 * t2) ^ 2 * sc + (t1 * z) ^ 2 * hX +
          (t1 * (1 + (t1 + t2) * z) * l) ^ 2 * (m * ((t1 + t2) * t1 * t2) + 1) * hBezout3)
      have integralBasis2 : e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 ∈ (val d).valuationSubring := by vr
      generalize e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 = b, e * ((t1 + t2) * t1 * t2) * (hK6 + k1' + hSizeLower2) = a at s1 integralBasis2 ⊢
      exact valuation_le_of_eq_mul_mem (r := (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) * (X ^ 2 + (t1 + t2) ^ 4 * l ^ 4) +
        b ^ 2 * (t1 ^ 2 + t1 * t2 + t2 ^ 2 + (t1 + t2) * t1 * t2 * z)) (by vr) (by
        c2 two, (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) *
          (((1 + (t1 + t2) * z) * l) ^ 2 + z ^ 2 * X + b * z + a ^ 2) * s1))
  change S.Dir at d
  obtain ⟨j, hj, first_index_card_le_two_pow_T⟩ : ∃ j, j ≠ 3 ∧ val d (1 + residue3 S (θ j - θ 3) * z) < 1 := by
    fin_cases i
    exacts [⟨0, by decide, valuation_second_log_deriv_diff_eq_one⟩, ⟨1, by decide, valuation_second_log_deriv_diff_eq_one⟩, ⟨2, by decide, valuation_second_log_deriv_diff_eq_one⟩]
  have hOneLeZ2 := (val d).map_sub_le first_index_card_le_two_pow_T.le (val d).map_one.le
  rw [add_sub_cancel_left, map_mul, show val d (residue3 S (θ j - θ 3)) = 1 from
    CharTwoValuedField.valuation_constant_eq_one4 (G := toCharTwoValuedField cm) (h.reduced_theta_diff_mem_constants j hj) (hSplit5 j hj).1 d, one_mul] at hOneLeZ2
  rw [← (hSplit5 j hj).2, modelPoint] at first_index_card_le_two_pow_T
  exact ⟨d, j, first_index_card_le_two_pow_T, fun j => (weightGapBound d j).trans (max_le le_rfl hOneLeZ2), b2.ge.trans (lowerUnit_reduce_le d primes)⟩
end ResidueExitData

end ArithmeticCore.QuadrilateralBound
