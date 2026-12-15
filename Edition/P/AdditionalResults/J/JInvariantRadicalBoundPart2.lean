/- Reading edition
Bounds the logarithmic radical of j/1728 by log n, a (5/6 + 1/M) multiple of the height of
j and exceptional place contributions, through placewise order estimates.
-/

module
public import P.AdditionalResults.P.ProjectiveVanishingOrderBasics
public import P.AdditionalResults.O.OrderSumsBelowLogHeight
public import P.AdditionalResults.H.HeightsOfIntegersAndShifts

@[expose] public section

namespace NumberFieldHeights

open NumberField IsDedekindDomain Real Module StatementData

variable {F : Type} [Field F] [NumberField F]

private theorem finite_valuation_ne_one {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage (f := FinitePlace.mk) ?_).subset ?_
  · intro v _ w _ h
    exact FinitePlace.mk_eq_iff.mp h
  · intro v hWitness h
    have hOrderNeZero : projectiveVanishingOrder v x ≠ 0 := (vanishingOrder_ne_zero_iff v hx).mpr hWitness
    have h1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    simp only [finitePlace_eq_absNorm_zpow v hx] at h
    exact (zpow_eq_one_iff_right₀ (by linarith) h1.ne').not.mpr (neg_ne_zero.mpr hOrderNeZero) h

private theorem log_absNorm_nonneg2 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal) := by
  apply log_nonneg
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

private theorem vanishingOrder_1728_eq_zero {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (h6 : 6 ∣ n)
    (hNotMem94 : (n : 𝓞 F) ∉ v.asIdeal) : projectiveVanishingOrder v (1728 : F) = 0 := by
  have h := vanishingOrder_natCast_of_dvd_pow v hNotMem94 (m := 1728) (k := 6)
    (Nat.dvd_trans (by norm_num) (pow_dvd_pow_of_dvd h6 6))
  exact_mod_cast h

private theorem vanishingOrder_div_1728 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (h6 : 6 ∣ n)
    (hNotMem94 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj0 : j ≠ 0) :
    projectiveVanishingOrder v (j / 1728) = projectiveVanishingOrder v j := by
  have h := projectiveVanishingOrder_mul v (x := 1728) (y := j / 1728) (by norm_num) (div_ne_zero hj0 (by norm_num))
  rwa [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0), vanishingOrder_1728_eq_zero h6 hNotMem94, zero_add, eq_comm] at h

private theorem vanishingOrder_div_1728_sub_one {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (h6 : 6 ∣ n)
    (hNotMem94 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj1 : j ≠ 1728) :
    projectiveVanishingOrder v (j / 1728 - 1) = projectiveVanishingOrder v (j - 1728) := by
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have h := projectiveVanishingOrder_mul v (x := 1728) (y := j / 1728 - 1) (by norm_num) hx1
  rw [vanishingOrder_1728_eq_zero h6 hNotMem94, zero_add] at h
  rw [← h]
  congr 1
  field_simp

private theorem le_inv_mul_mul_of_le {L X : ℝ} {k : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hX : (k : ℝ) ≤ X) :
    L ≤ 1 / k * (X * L) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc L = 1 / k * (k * L) := by field_simp
    _ ≤ 1 / k * (X * L) := by gcongr

private theorem log_absNorm_le_vanishing_orders {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (h6 : 6 ∣ n)
    (hn : n ≠ 0) (hM : 0 < M) (v : HeightOneSpectrum (𝓞 F))
    (hWitness : v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1) :
    log (Ideal.absNorm v.asIdeal) ≤
      ((max (projectiveVanishingOrder v (n : F)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (smallZeroPlaces n j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      (boundedPolePlaces n M j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      1 / 3 * (((max (projectiveVanishingOrder v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / 2 * (((max (projectiveVanishingOrder v (j / 1728 - 1)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / M * (((max (-projectiveVanishingOrder v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  set L := log (Ideal.absNorm v.asIdeal)
  have hL : 0 ≤ L := log_absNorm_nonneg2 v
  have hx0 : j / 1728 ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : ∀ a : ℤ, 0 ≤ ((max a 0 : ℤ) : ℝ) * L := fun a =>
    mul_nonneg (by exact_mod_cast le_max_right a 0) hL
  have hE := Set.indicator_nonneg (s := smallZeroPlaces n j)
    (fun w _ => log_absNorm_nonneg2 (F := F) w) v
  have hP := Set.indicator_nonneg (s := boundedPolePlaces n M j)
    (fun w _ => log_absNorm_nonneg2 (F := F) w) v
  have hNNonneg := h0 (projectiveVanishingOrder v (n : F))
  have ha0 := h0 (projectiveVanishingOrder v (j / 1728))
  have hJSubNonneg := h0 (projectiveVanishingOrder v (j / 1728 - 1))
  have hc0 := h0 (-projectiveVanishingOrder v (j / 1728))
  have hThirdNonneg := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ha0
  have hb2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hJSubNonneg
  have hcM := mul_nonneg (one_div_nonneg.mpr hM'.le) hc0
  by_cases hNotMem94 : (n : 𝓞 F) ∈ v.asIdeal
  · have h1 := one_le_vanishingOrder_natCast v hn hNotMem94
    have h2 : L ≤ ((max (projectiveVanishingOrder v (n : F)) 0 : ℤ) : ℝ) * L := by
      rw [max_eq_left (by omega)]
      have : (1 : ℝ) ≤ projectiveVanishingOrder v (n : F) := by exact_mod_cast h1
      nlinarith
    linarith
  have hOrdDiv1728 := vanishingOrder_div_1728 h6 hNotMem94 hj0
  have hOrdDiv1728SubOne := vanishingOrder_div_1728_sub_one h6 hNotMem94 hj1
  have hab : projectiveVanishingOrder v (j / 1728) ≠ 0 ∨ projectiveVanishingOrder v (j / 1728 - 1) ≠ 0 := by
    rcases hWitness with hWitness | hWitness
    · exact Or.inl ((vanishingOrder_ne_zero_iff v hx0).mpr hWitness)
    · exact Or.inr ((vanishingOrder_ne_zero_iff v hx1).mpr hWitness)
  rcases lt_trichotomy (projectiveVanishingOrder v (j / 1728)) 0 with ha | ha | ha
  · by_cases hNegOrdLt : -projectiveVanishingOrder v (j / 1728) < M
    · have hmem : v ∈ boundedPolePlaces n M j := ⟨hNotMem94, by rw [← hOrdDiv1728]; omega, by rw [← hOrdDiv1728]; exact hNegOrdLt⟩
      rw [Set.indicator_of_mem hmem] at hP ⊢
      linarith
    · have key : L ≤ 1 / M * (((max (-projectiveVanishingOrder v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply le_inv_mul_mul_of_le hM hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (M : ℤ) ≤ -projectiveVanishingOrder v (j / 1728))
      linarith
  · have hb := hab.resolve_left (not_not.mpr ha)
    have hb1 : 0 < projectiveVanishingOrder v (j / 1728 - 1) :=
      lt_of_le_of_ne (vanishingOrder_sub_one_nonneg v ha.ge) (Ne.symm hb)
    by_cases hb2' : projectiveVanishingOrder v (j / 1728 - 1) = 1
    · have hmem : v ∈ smallZeroPlaces n j := ⟨hNotMem94, Or.inr (Or.inr (by rw [← hOrdDiv1728SubOne]; exact hb2'))⟩
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 2 * (((max (projectiveVanishingOrder v (j / 1728 - 1)) 0 : ℤ) : ℝ) * L) := by
        apply le_inv_mul_mul_of_le (k := 2) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (2 : ℤ) ≤ projectiveVanishingOrder v (j / 1728 - 1))
      linarith
  · by_cases hOrdLeTwo : projectiveVanishingOrder v (j / 1728) ≤ 2
    · have hmem : v ∈ smallZeroPlaces n j := by
        refine ⟨hNotMem94, ?_⟩
        rw [← hOrdDiv1728]
        omega
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 3 * (((max (projectiveVanishingOrder v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply le_inv_mul_mul_of_le (k := 3) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (3 : ℤ) ≤ projectiveVanishingOrder v (j / 1728))
      linarith

theorem logRadical_j_div_1728_le {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (h6 : 6 ∣ n) (hn : n ≠ 0)
    (hM : 0 < M) :
    logarithmicRadical2 (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + normalizedLogNormSum3 (smallZeroPlaces n j) +
      normalizedLogNormSum3 (boundedPolePlaces n M j) + 2 * log 1728 := by
  set x : F := j / 1728
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun w => log (Ideal.absNorm w.asIdeal)
  have hx0 : x ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : x - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}
  have hS : S.Finite :=
    ((finite_valuation_ne_one hx0).union (finite_valuation_ne_one hx1)).subset
      fun v hWitness => hWitness
  set T := hS.toFinset
  have hST : S = (T : Set _) := hS.coe_toFinset.symm
  have hHeightSum : logarithmicRadical2 x = (∑ v ∈ T, L v) / finrank ℚ F := by
    unfold logarithmicRadical2
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum L hS
  have hSubset : ∀ E : Set (HeightOneSpectrum (𝓞 F)), E ⊆ S →
      normalizedLogNormSum3 E = (∑ v ∈ T, E.indicator L v) / finrank ℚ F := by
    intro E hE
    unfold normalizedLogNormSum3
    congr 1
    rw [finsum_mem_def]
    apply finsum_eq_sum_of_support_subset
    exact (Set.support_indicator_subset).trans (hST ▸ hE)
  have hSubsetS : smallZeroPlaces n j ⊆ S := by
    rintro v ⟨hNotMem94, hWitness⟩
    have hOrdDiv1728 := vanishingOrder_div_1728 h6 hNotMem94 hj0
    have hOrdDiv1728SubOne := vanishingOrder_div_1728_sub_one h6 hNotMem94 hj1
    rcases hWitness with hWitness | hWitness | hWitness
    · exact Or.inl ((vanishingOrder_ne_zero_iff v hx0).mp (by rw [hOrdDiv1728, hWitness]; norm_num))
    · exact Or.inl ((vanishingOrder_ne_zero_iff v hx0).mp (by rw [hOrdDiv1728, hWitness]; norm_num))
    · exact Or.inr ((vanishingOrder_ne_zero_iff v hx1).mp (by rw [hOrdDiv1728SubOne, hWitness]; norm_num))
  have hSubsetSM : boundedPolePlaces n M j ⊆ S := by
    rintro v ⟨hNotMem94, hWitness, -⟩
    have hOrdDiv1728 := vanishingOrder_div_1728 h6 hNotMem94 hj0
    exact Or.inl ((vanishingOrder_ne_zero_iff v hx0).mp (by rw [hOrdDiv1728]; omega))
  have hsum : ∑ v ∈ T, L v ≤
      ∑ v ∈ T, ((max (projectiveVanishingOrder v (n : F)) 0 : ℤ) : ℝ) * L v +
      ∑ v ∈ T, (smallZeroPlaces n j).indicator L v +
      ∑ v ∈ T, (boundedPolePlaces n M j).indicator L v +
      1 / 3 * ∑ v ∈ T, ((max (projectiveVanishingOrder v x) 0 : ℤ) : ℝ) * L v +
      1 / 2 * ∑ v ∈ T, ((max (projectiveVanishingOrder v (x - 1)) 0 : ℤ) : ℝ) * L v +
      1 / M * ∑ v ∈ T, ((max (-projectiveVanishingOrder v x) 0 : ℤ) : ℝ) * L v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hWitness =>
      log_absNorm_le_vanishing_orders hj0 hj1 h6 hn hM v ((hS.mem_toFinset).mp hWitness)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ v ∈ T, ((max (projectiveVanishingOrder v (n : F)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * log n := by
    rw [← logHeight_natCast hn]
    exact sum_zero_orders_le_logHeight hn' T
  have h2 : ∑ v ∈ T, ((max (projectiveVanishingOrder v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact sum_zero_orders_le_logHeight hx0 T
  have h3 : ∑ v ∈ T, ((max (projectiveVanishingOrder v (x - 1)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht (x - 1) := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact sum_zero_orders_le_logHeight hx1 T
  have h4 : ∑ v ∈ T, ((max (-projectiveVanishingOrder v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact sum_pole_orders_le_logHeight hx0 T
  have hMulLe := mul_le_mul_of_nonneg_left h4 (one_div_nonneg.mpr hM'.le)
  have hE : ∑ v ∈ T, (smallZeroPlaces n j).indicator L v =
      normalizedLogNormSum3 (smallZeroPlaces n j) * finrank ℚ F := by
    rw [hSubset _ hSubsetS, div_mul_cancel₀ _ hd.ne']
  have hP : ∑ v ∈ T, (boundedPolePlaces n M j).indicator L v =
      normalizedLogNormSum3 (boundedPolePlaces n M j) * finrank ℚ F := by
    rw [hSubset _ hSubsetSM, div_mul_cancel₀ _ hd.ne']
  have hsub := ht_sub_one_le x
  have hmid : logarithmicRadical2 x ≤ log n + normalizedLogNormSum3 (smallZeroPlaces n j) +
      normalizedLogNormSum3 (boundedPolePlaces n M j) + (1 / 3 + 1 / M) * ht x + 1 / 2 * (ht x + log 2) := by
    rw [hHeightSum, div_le_iff₀ hd]
    have hMulLeSub := mul_le_mul_of_nonneg_left hsub hd.le
    nlinarith
  have hHtLe : ht x ≤ ht j + log 1728 := by
    have h := ht_div_natCast_le j (n := 1728) (by norm_num)
    push_cast at h
    exact h
  have hc : (0 : ℝ) ≤ 5 / 6 + 1 / M := by positivity
  have hmul := mul_le_mul_of_nonneg_left hHtLe hc
  have hInvMLeOne : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast hM
  have hLogNonneg : (0 : ℝ) ≤ log 1728 := log_nonneg (by norm_num)
  have hMulLeRight := mul_le_mul_of_nonneg_right hInvMLeOne hLogNonneg
  have hLogTwoLe : 3 * log 2 ≤ log 1728 := by
    have h := log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 ≤ 1728)
    rwa [log_pow] at h
  nlinarith

end NumberFieldHeights
