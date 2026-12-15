/- Reading edition
Derives integrality and strict valuation bounds for differential expressions at order
eight and finds a direction where a linear factor is small while P has valuation one.
-/

import P.Arithmetic.Q.QuadrilateralResidueSquareIdentities

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples GaussNorm

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {E : Derivation K F F} {u θ η : Fin 4 → F} {δ : F → F}
variable (E u θ η δ) in
def valuationTestList : List F := [1, normalizedRatio u 0, normalizedRatio u 1, normalizedRatio u 2, logDerivWronskian E u, normalizedRatio u 0 * alternatingLogDeriv E u ^ 7, normalizedRatioWeight u * cubicWronskian E u ^ 4, normalizedRatioWeight u * correctedDifferentialForm E u θ ^ 4,
  alternatingWronskianCombination E u θ η δ, correctedLogDeriv E u θ η δ 1, normalizedRatio u 0 * yLow E u θ η δ ^ 4, normalizedRatio u 0 * logDerivDiff E u 0 3 ^ 8, normalizedRatio u 0 * mixedLogDerivDet E u δ ^ 8,
  logDerivDiff E u 1 3 * logDerivDiff E u 0 3 ^ 2 / 56, correctedDifferentialForm E u θ - logDerivDiff E u 1 3 * logDerivDiff E u 0 3 ^ 2 / 56,
  -mixedLogDet E u θ η δ * logDerivDiff E u 0 3 ^ 2 / 56, yLow E u θ η δ - -mixedLogDet E u θ η δ * logDerivDiff E u 0 3 ^ 2 / 56,
  δ (normalizedRatio u 0) / normalizedRatio u 0 * logDerivDiff E u 1 3, δ (normalizedRatio u 1) / normalizedRatio u 1 * logDerivDiff E u 0 3, δ (normalizedRatio u 1) / normalizedRatio u 1,
  mixedLogDet E u θ η δ / logDerivWronskian E u * logDerivDiff E u 1 3, logDerivDiff E u 1 3]
section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ}
variable (E u θ η δ O) in
structure RegularQuadrilateral : Prop extends Datum2 E u θ η where
  standardPencil : ∀ g ∈ O, E g ∈ O
  hInvol : ∀ g ∈ O, δ g ∈ O
  g : ∀ i, i ≠ 0 → normalizedRatio u i ∈ O ∧ (normalizedRatio u i)⁻¹ ∈ O
  c : ∀ i, θ i ∈ O ∧ η i ∈ O
  inv_seven_mem_valuation_subring : (7 : F)⁻¹ ∈ O
variable (h : RegularQuadrilateral E u θ η δ O)
include h
omit [CharZero F] in
theorem RegularQuadrilateral.all : ∀ i, i ≠ 0 → logDerivDiff E u i 3 ∈ O ∧ E (logDerivDiff E u i 3) ∈ O ∧ correctedDeltaDiff E u θ η δ i 3 ∈ O ∧ δ (normalizedRatio u i) / normalizedRatio u i ∈ O :=
  fun i hi => by
    have a : logDerivDiff E u i 3 ∈ O := by
      rw [← h.toDatum2.log_deriv_normalized_ratio, logDeriv2, div_eq_mul_inv]; exact mul_mem (h.standardPencil _ (h.g i hi).1) (h.g i hi).2
    exact ⟨a, h.standardPencil _ a, add_mem (sub_mem (h.c i).2 (h.c 3).2) (h.hInvol _ (sub_mem a (sub_mem (h.c i).1 (h.c 3).1))),
      by rw [div_eq_mul_inv]; exact mul_mem (h.hInvol _ (h.g i hi).1) (h.g i hi).2⟩
omit [CharZero F] in
theorem RegularQuadrilateral.normalizedRatioWeight : ∃ r ∈ O, normalizedRatioWeight u = normalizedRatio u 0 * r :=
  ⟨_, mul_mem (h.g 1 (by decide)).1 (pow_mem (h.g 2 (by decide)).2 3), by rw [QuadrilateralBound.normalizedRatioWeight]; ring⟩
theorem RegularQuadrilateral.quadraticCorrection2 : ∃ β ∈ O, ∃ β' ∈ O, correctedDifferentialForm E u θ = logDerivDiff E u 1 3 * (E (logDerivDiff E u 0 3) + logDerivDiff E u 0 3 ^ 2 / 7) + β * logDerivDiff E u 0 3 + β' := by
  obtain ⟨_, _, -⟩ := h.all 1 (by decide)
  have := (h.c 0).1; have := (h.c 3).1; have := h.inv_seven_mem_valuation_subring
  exact ⟨12 * 7⁻¹ * logDerivDiff E u 1 3 * (θ 0 - θ 3) - E (logDerivDiff E u 1 3) - logDerivDiff E u 1 3 ^ 2, by vr,
    -(6 * 7⁻¹ * logDerivDiff E u 1 3 * (θ 0 - θ 3) ^ 2), by vr, by simp only [correctedDifferentialForm, cubicWronskian, wronskian6, logDerivError]; ring⟩
omit [CharZero F] in
theorem RegularQuadrilateral.wronskian_and_corrected_log_deriv_mem : logDerivWronskian E u ∈ O ∧ mixedLogDet E u θ η δ ∈ O ∧ ((logDerivWronskian E u)⁻¹ ∈ O → correctedLogDeriv E u θ η δ 1 ∈ O) := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  have : mixedLogDet E u θ η δ ∈ O := by rw [mixedLogDet]; vr
  exact ⟨by rw [logDerivWronskian, wronskian6]; vr, this, fun _ => by rw [correctedLogDeriv, div_eq_mul_inv (mixedLogDet E u θ η δ)]; vr⟩
theorem RegularQuadrilateral.mixedQuadraticCorrection (M0 : logDerivWronskian E u ≠ 0) {r r' : F} (hr : r ∈ O) (hr' : r' ∈ O) (e : δ (alternatingLogDeriv E u) = alternatingLogDeriv E u * r + r')
    (h0 : δ (normalizedRatio u 0) / normalizedRatio u 0 ∈ O) : ∃ β ∈ O, ∃ β' ∈ O,
      yLow E u θ η δ = -mixedLogDet E u θ η δ * (E (logDerivDiff E u 0 3) + logDerivDiff E u 0 3 ^ 2 / 7) + β * logDerivDiff E u 0 3 + β' := by
  obtain ⟨_, _, _, -⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.wronskian_and_corrected_log_deriv_mem
  have := h.inv_seven_mem_valuation_subring
  obtain ⟨n, hn⟩ : ∃ n, n = r * logDerivWronskian E u - (correctedDeltaDiff E u θ η δ 1 3 * E (logDerivDiff E u 2 3) - correctedDeltaDiff E u θ η δ 2 3 * E (logDerivDiff E u 1 3)) +
    logDerivWronskian E u * (δ (normalizedRatio u 0) / normalizedRatio u 0) * 7⁻¹ := ⟨_, rfl⟩
  have : n ∈ O := by rw [hn]; vr
  refine ⟨n - mixedLogDet E u θ η δ * (logDerivDiff E u 2 3 - logDerivDiff E u 1 3) * 7⁻¹, by vr, (logDerivDiff E u 2 3 - logDerivDiff E u 1 3) * n +
    mixedLogDet E u θ η δ * (E (logDerivDiff E u 1 3) - E (logDerivDiff E u 2 3)) + r' * logDerivWronskian E u, by vr, ?_⟩
  have e1 := mul_div_cancel₀ (mixedLogDet E u θ η δ) M0
  rw [yLow, correctedLogDeriv, alternatingWronskianCombination, e, hn]
  generalize mixedLogDet E u θ η δ / logDerivWronskian E u = ρ at e1
  simp only [mixedLogDet, wronskian6, alternatingLogDeriv, map_add, map_sub] at e1 ⊢
  linear_combination -(logDerivDiff E u 0 3 - logDerivDiff E u 1 3 + logDerivDiff E u 2 3) * logDerivDiff E u 0 3 / 7 * e1
theorem RegularQuadrilateral.weighted_forms_mem_of_normalized_ratio_unit (h0 : normalizedRatio u 0 ∈ O ∧ (normalizedRatio u 0)⁻¹ ∈ O) : normalizedRatio u 0 * alternatingLogDeriv E u ^ 7 ∈ O ∧ QuadrilateralBound.normalizedRatioWeight u * cubicWronskian E u ^ 4 ∈ O ∧
    QuadrilateralBound.normalizedRatioWeight u * correctedDifferentialForm E u θ ^ 4 ∈ O ∧ alternatingWronskianCombination E u θ η δ ∈ O ∧ (logDerivWronskian E u ≠ 0 → normalizedRatio u 0 * yLow E u θ η δ ^ 4 ∈ O) ∧
    normalizedRatio u 0 * logDerivDiff E u 0 3 ^ 8 ∈ O ∧ normalizedRatio u 0 * mixedLogDerivDet E u δ ^ 8 ∈ O := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.wronskian_and_corrected_log_deriv_mem
  obtain ⟨r, _, e⟩ := h.normalizedRatioWeight
  obtain ⟨b, _, b', _, e'⟩ := h.quadraticCorrection2
  have := h.inv_seven_mem_valuation_subring; have := h0.1
  have c : logDerivDiff E u 0 3 ∈ O := by rw [← h.toDatum2.log_deriv_normalized_ratio, logDeriv2, div_eq_mul_inv]; exact mul_mem (h.standardPencil _ h0.1) h0.2
  have x : δ (normalizedRatio u 0) / normalizedRatio u 0 ∈ O := by rw [div_eq_mul_inv]; exact mul_mem (h.hInvol _ h0.1) h0.2
  have g : alternatingLogDeriv E u ∈ O := by rw [alternatingLogDeriv]; vr
  have := h.standardPencil _ c; have := h.standardPencil _ g; have dg := h.hInvol _ g
  refine ⟨by vr, by rw [e, cubicWronskian, wronskian6]; vr, by rw [e, e', div_eq_mul_inv]; vr, by rw [alternatingWronskianCombination, wronskian6, wronskian6]; vr, fun M0 => ?_, by vr,
    by rw [mixedLogDerivDet]; vr⟩
  obtain ⟨b, _, b', _, e⟩ := h.mixedQuadraticCorrection M0 (zero_mem _) dg (by ring) x
  rw [e, div_eq_mul_inv]; vr
end

theorem weighted_y_low_lt_of_order_eight {w v : Valuation F Γ} {t : F} {Y : Γ} (hWitness : IsGeometricValuation K v) (ht : secondaryOrder (v t) = 1)
    (h : RegularQuadrilateral E u θ η δ v.valuationSubring) (hd : ∀ g, v (δ g) ≤ v g) (hm : secondaryOrder (v (normalizedRatio u 0)) = (8 : ℕ))
    (growthBound_scale : ∀ x ∈ valuationTestList E u θ η δ, ∀ y ∈ valuationTestList E u θ η δ, v y < v x → w y < w x) (hYM : v (logDerivWronskian E u) = 1) (va : v (logDerivDiff E u 1 3) = 1)
    (hvLe : v (normalizedRatio u 0 * yLow E u θ η δ ^ 4) = 1) (h2 : w 2 < 1) (det_and_log_diff_are_units : w (logDerivWronskian E u) = 1) (haMem2 : w (logDerivDiff E u 1 3) = 1)
    (hY : w 2 ≤ Y) (hz : w (normalizedRatio u 0 * correctedDifferentialForm E u θ ^ 4) ≤ w 2 ^ 12) (hA : w (correctedLogDeriv E u θ η δ 1) ≤ Y)
    (hIndexJ : w (normalizedRatio u 0 * mixedLogDerivDet E u δ ^ 8) < w 2 ^ 8) : w (normalizedRatio u 0 * yLow E u θ η δ ^ 4) < Y ^ 4 := by
  have normalized_ratio_properties := h.toDatum2.normalized_ratio_properties 0
  have M0 : logDerivWronskian E u ≠ 0 := fun z => by simpa [z] using hYM
  have x0 : δ (normalizedRatio u 0) / normalizedRatio u 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 normalized_ratio_properties))]; exact hd _
  obtain ⟨r, hr, e⟩ := exists_mul_of_valuation_le (hd (alternatingLogDeriv E u))
  obtain ⟨b, b1, b', b2, e1⟩ := h.mixedQuadraticCorrection M0 hr (zero_mem _) (by linear_combination e) x0
  obtain ⟨c, c1, c', finiteness_branch_of_auxiliary_results, e2⟩ := h.quadraticCorrection2
  have l1 := (lead hWitness ht h.standardPencil normalized_ratio_properties hm (neg_mem h.wronskian_and_corrected_log_deriv_mem.2.1) b1 b2 (by rwa [h.toDatum2.log_deriv_normalized_ratio]) (by omega)).2.2 rfl (Or.inr hvLe)
  have routing_lower_bound := (lead (X := correctedDifferentialForm E u θ) hWitness ht h.standardPencil normalized_ratio_properties hm va.le c1 finiteness_branch_of_auxiliary_results (by rwa [h.toDatum2.log_deriv_normalized_ratio]) (by omega)).2.2 rfl
  rw [h.toDatum2.log_deriv_normalized_ratio] at l1 routing_lower_bound
  replace routing_lower_bound := routing_lower_bound (Or.inl (by
    rw [← hvLe, map_mul, map_mul, map_pow, map_pow, v.map_eq_of_sub_lt l1.1]
    simp only [map_div₀, map_mul, va, l1.2.1]))
  have hWidthBound := w.map_eq_of_sub_lt (growthBound_scale _ (by simp [valuationTestList]) _ (by simp [valuationTestList]) l1.1)
  have two_mul_dist_le_of_geodesics := w.map_eq_of_sub_lt (growthBound_scale _ (by simp [valuationTestList]) _ (by simp [valuationTestList]) routing_lower_bound.1)
  have p2 : 0 < w 2 := zero_lt_iff.2 (w.ne_zero_iff.2 two_ne_zero)
  have hFiftySix : w 56 = w 2 ^ 3 := by
    rw [show (56 : F) = 2 ^ 3 * 7 by norm_num, map_mul, map_pow,
      valuation_eq_one_of_sub_le_two (x := 7) h2 w.map_one (valuation_le_of_eq_mul_mem (r := 3) (ofNat_mem _ _) (by norm_num)), mul_one]
  have sz : ∀ α X, w X = w (α * logDerivDiff E u 0 3 ^ 2 / 56) → w (normalizedRatio u 0 * X ^ 4) * w 2 ^ 12 =
      w (normalizedRatio u 0 * logDerivDiff E u 0 3 ^ 8) * w α ^ 4 := fun α X e => by
    rw [map_mul, map_pow, e, show 12 = 3 * 4 from rfl, pow_mul, ← hFiftySix]
    simp only [← map_pow, ← map_mul]
    congr 1; ring
  have s1 := sz _ _ hWidthBound
  have s2 := (sz _ _ two_mul_dist_le_of_geodesics).ge.trans (mul_le_mul' hz le_rfl)
  rw [haMem2, one_pow, mul_one] at s2
  have inverseStageScale : w (-mixedLogDet E u θ η δ) = w (mixedLogDet E u θ η δ / logDerivWronskian E u * logDerivDiff E u 1 3) := by
    rw [Valuation.map_neg, map_mul, map_div₀, det_and_log_diff_are_units, haMem2, div_one, mul_one]
  have approxPoint : 0 < Y ^ 4 := pow_pos (p2.trans_le hY) 4
  refine lt_of_mul_lt_mul_right (a := w 2 ^ 12) ?_ zero_le'
  rw [s1]
  rcases le_or_gt (w (-mixedLogDet E u θ η δ)) Y with k | k
  · refine (mul_le_mul' s2 (pow_le_pow_left' k 4)).trans_lt ?_
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left approxPoint (pow_lt_one₀ zero_le' h2 (by norm_num))) (pow_pos p2 12)
  · have k1_2 : w (δ (normalizedRatio u 1) / normalizedRatio u 1) = w (mixedLogDet E u θ η δ / logDerivWronskian E u * logDerivDiff E u 1 3) :=
      w.map_eq_of_sub_lt (hA.trans_lt (k.trans_eq inverseStageScale))
    have k2 : v (δ (normalizedRatio u 1) / normalizedRatio u 1) = 1 := le_antisymm (h.all 1 (by decide)).2.2.2 (le_of_not_gt fun z =>
      (growthBound_scale _ (by simp [valuationTestList]) _ (by simp [valuationTestList]) (by
        rwa [map_mul, map_div₀ v (mixedLogDet E u θ η δ), hYM, va, ← Valuation.map_neg v (mixedLogDet E u θ η δ), l1.2.1, div_one, mul_one])).ne k1_2)
    have hLower8 : w (mixedLogDerivDet E u δ) = w (δ (normalizedRatio u 1) / normalizedRatio u 1 * logDerivDiff E u 0 3) :=
      w.map_sub_eq_of_lt_right (growthBound_scale _ (by simp [valuationTestList]) _ (by simp [valuationTestList]) (by
        rw [map_mul, map_mul, va, k2, mul_one, one_mul]; exact lt_of_le_of_lt x0 l1.2.2))
    rw [map_mul, map_pow, hLower8, map_mul, k1_2, ← inverseStageScale, mul_pow, mul_left_comm, ← map_pow w (logDerivDiff E u 0 3), ← map_mul] at hIndexJ
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 zero_le' ?_) (mul_le_mul' (pow_le_pow_left' hY 4) le_rfl)
    rw [mul_pow, ← pow_mul, pow_two, mul_assoc, mul_comm _ (w _ ^ (4 * 2))]
    refine (mul_le_mul' s2 le_rfl).trans_lt ((mul_lt_mul_of_pos_left hIndexJ (mul_pos (pow_pos p2 12) (pow_pos p2 12))).trans_eq ?_)
    simp only [← pow_add, ← pow_mul]

theorem exists_linear_factor_exit_with_unit {κ : Type} [Field κ] {G : CharTwoValuedField κ} {z P a b : κ} {t : Fin 3 → κ} (hz : z ∉ G.C) (ht : ∀ i, t i ∈ G.C ∧ t i ≠ 0)
    (e : t 0 = t 1 + t 2) (ha : a ∈ G.C) (hb : b ∈ G.C) (hP : G.H z 4 P) (h0 : b ≠ 0 ∨ a = 0 ∧ P ≠ 0)
    (h : ∀ d, G.v d z < 1 → G.v d (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) ≤ G.v d z ^ 4) :
    ∃ d i, G.v d (1 + t i * z) < 1 ∧ G.v d P = 1 := by
  have two := G.two
  have c0 := (ht 0).1; have c1 := (ht 1).1; have finiteness_branch_of_auxiliary_results := (ht 2).1
  have z0 := CharTwoValuedField.t_ne_zero hz
  have hN : G.H z 4 (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) := by hh
  obtain ⟨k, hk, hRewrite7⟩ : ∃ k ∈ G.C, P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2 = k * z ^ 4 := by
    refine ⟨_, G.reg _ fun d => ?_, (div_mul_cancel₀ _ (pow_ne_zero 4 z0)).symm⟩
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 z0)) 4)]
    exact (lt_or_ge (G.v d z) 1).elim (h d) fun c => by simpa [max_eq_right c] using hN d
  by_contra no
  have key : ∀ i, k + b ^ 2 * t i ^ 2 = 0 := fun i => by
    obtain ⟨d, hd⟩ : ∃ d, G.v d (1 + t i * z) < 1 := by_contra fun c => hz (by
      have := G.C.inv_mem (G.reg (1 + t i * z)⁻¹ fun d => by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun y => c ⟨d, y⟩))
      rw [inv_inv] at this
      have := mul_mem (G.C.inv_mem (ht i).1) (sub_mem this (one_mem _))
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ (ht i).2] at this)
    have hOneLeZ2 : G.v d z = 1 := by
      have := (G.v d).map_one_add_of_lt hd
      rwa [show 1 + (1 + t i * z) = t i * z by c2 two, two, map_mul, CharTwoValuedField.valuation_constant_eq_one4 (ht i).1 (ht i).2, one_mul] at this
    have r : ∀ {n x}, G.H z n x → G.v d x ≤ 1 := fun c => by simpa [hOneLeZ2] using c d
    obtain ⟨y, hy, hScale8⟩ : ∃ y, G.H z 2 y ∧ (1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z) = (1 + t i * z) * y := by
      fin_cases i
      exacts [⟨(1 + t 1 * z) * (1 + t 2 * z), by hh, mul_assoc _ _ _⟩, ⟨(1 + t 0 * z) * (1 + t 2 * z), by hh,
        show _ = (1 + t 1 * z) * _ by ring⟩, ⟨(1 + t 0 * z) * (1 + t 1 * z), by hh, mul_comm _ _⟩]
    have ci := (ht i).1
    have s1 := mul_lt_one_of_lt_of_le hd (r (show G.H z 3 (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) by hh))
    rw [← map_mul] at s1
    have s2 := (G.v d).map_add_lt ((r hP).lt_of_ne fun c => no ⟨d, i, hd, c⟩) s1
    rw [show P + (1 + t i * z) * (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) = (k + b ^ 2 * t i ^ 2) * z ^ 4 by
      c2 two, hRewrite7 + a * hScale8, map_mul, map_pow, hOneLeZ2, one_pow, mul_one] at s2
    exact by_contra fun c => s2.ne (CharTwoValuedField.valuation_constant_eq_one4 (add_mem hk (mul_mem (pow_mem hb 2) (pow_mem ci 2))) c d)
  have prodB : b = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (show (b * t 0) ^ 2 = 0 by
    rw [e]; c2 two, key 1 + key 2))).resolve_right (ht 0).2
  obtain ⟨a0, P0⟩ := h0.resolve_left fun c => c prodB
  have := key 0
  rw [prodB] at this hRewrite7
  rw [a0] at hRewrite7
  exact P0 (by linear_combination hRewrite7 + z ^ 4 * this)

end ArithmeticCore.QuadrilateralBound
