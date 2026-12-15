/- Reading edition
Uses zero and pole orders at places to bound the support of a pair whose shifted products
are squares by half their summed heights plus a bad set contribution.
-/

module

public import P.Consequences.C.ConjugateProductsAndFourPointDistances
public import P.Consequences.P.PrimeLogBoundsByHeight
public import P.Consequences.S.SquarePairLocalMultiplicity

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Module StatementData ArithmeticCore.V.Vojta AuxiliaryLemmas

variable {F : Type} [Field F] [NumberField F]

private theorem finite_one_lt_valuation2 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem finite_valuation_lt_one {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (finite_one_lt_valuation2 y⁻¹).subset fun v hWitness => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at hWitness ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 hWitness

private theorem valuation_lt_one_of_order_ne_zero {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : numeratorMultiplicity v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [numeratorMultiplicity, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold numeratorMultiplicity at h
  omega

private theorem one_lt_valuation_of_pole_ne_zero {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : poleOrder v y ≠ 0) : 1 < v.valuation F y := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [poleOrder, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold poleOrder at h
  omega

private theorem order_weighted_sum_eq {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (numeratorMultiplicity v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * countingHeight y := by
  rw [countingHeight, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v hWitness => hT v ?_).symm
  exact valuation_lt_one_of_order_ne_zero (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hWitness))

private theorem pole_order_sum_eq {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (poleOrder v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * poleHeight y := by
  rw [poleHeight, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v hWitness => hT v ?_).symm
  exact one_lt_valuation_of_pole_ne_zero (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hWitness))

private noncomputable def combinedLocalOrder {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F)
    (z w : F) : ℕ :=
  ∑ i, numeratorMultiplicity v (z - p i) + poleOrder v z + ∑ i, numeratorMultiplicity v (w - q i) + poleOrder v w

open scoped Classical in
private theorem pair_support_le_half_heights {M : ℕ} {p q : Fin M → F} (hM : 1 ≤ M)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hGoodPrimes3 : ∀ v ∉ S, IsIntegralSeparatedPair v p q) {z w : F}
    (hzNe28 : ∀ i, z ≠ p i) (hwq : ∀ i, w ≠ q i) (hsq : ∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) :
    pairTruncCount (Finset.univ.image p) (Finset.univ.image q) z w ≤
      ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + normalizedLogNormSum S := by
  have hz (i : Fin M) : z - p i ≠ 0 := sub_ne_zero.2 (hzNe28 i)
  have hw (i : Fin M) : w - q i ≠ 0 := sub_ne_zero.2 (hwq i)
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hSubset : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1}.Finite := by
    simp only [Set.ofPred_or, Set.ofPred_exists]
    exact (finite_one_lt_valuation2 z).union ((finite_one_lt_valuation2 w).union
      ((Set.finite_iUnion fun i => finite_valuation_lt_one (hz i)).union
        (Set.finite_iUnion fun i => finite_valuation_lt_one (hw i))))
  set T := hSubset.toFinset
  have hSubset2 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ Finset.univ.image p, v.valuation F (z - a) < 1) ∨
        ∃ b ∈ Finset.univ.image q, v.valuation F (w - b) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
        (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1} := by
    intro v hWitness
    simpa only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and] using hWitness
  have hK := hSubset.subset hSubset2
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S →
      Real.log (Ideal.absNorm v.asIdeal) ≤
        (combinedLocalOrder v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) / 2 := by
    intro v hvMem hMem
    have h2 : (2 : ℝ) ≤ combinedLocalOrder v p q z w := by
      exact_mod_cast square_pair_local_multiplicity_bound F M p q v z w hM (hGoodPrimes3 v hMem) hzNe28 hwq hsq
        (hSubset2 (hK.mem_toFinset.1 hvMem))
    nlinarith [hL v]
  have hSumLog : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (∑ v ∈ T, (combinedLocalOrder v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S), Finset.sum_div]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hWitness => (Finset.mem_filter.1 hWitness).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v hWitness => hlocal v (Finset.mem_filter.1 hWitness).1
      (Finset.mem_filter.1 hWitness).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL v)) zero_le_two)
    intro v hWitness
    exact hSubset.mem_toFinset.2 (hSubset2 (hK.mem_toFinset.1 (Finset.mem_filter.1 hWitness).1))
  have hsplit : ∑ v ∈ T, (combinedLocalOrder v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (∑ i, countingHeight (z - p i) + poleHeight z + ∑ i, countingHeight (w - q i) +
        poleHeight w) := by
    simp only [combinedLocalOrder, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), mul_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => order_weighted_sum_eq fun v h => ?_)
      (pole_order_sum_eq fun v h => ?_))
      (Finset.sum_congr rfl fun i _ => order_weighted_sum_eq fun v h => ?_))
      (pole_order_sum_eq fun v h => ?_)
    exacts [hSubset.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨i, h⟩))), hSubset.mem_toFinset.2 (Or.inl h),
      hSubset.mem_toFinset.2 (Or.inr (Or.inr (Or.inr ⟨i, h⟩))), hSubset.mem_toFinset.2 (Or.inr (Or.inl h))]
  have hHeightSum : ∑ i, countingHeight (z - p i) + poleHeight z + ∑ i, countingHeight (w - q i) +
      poleHeight w ≤ ∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w := by
    gcongr with i _ i _
    exacts [(prime_log_height_bounds F _).2 (hz i), (prime_log_height_bounds F z).1,
      (prime_log_height_bounds F _).2 (hw i), (prime_log_height_bounds F w).1]
  have hmul := mul_le_mul_of_nonneg_left hHeightSum hd.le
  calc pairTruncCount (Finset.univ.image p) (Finset.univ.image q) z w
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (finrank ℚ F * ((∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w) / 2) +
          ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        gcongr
        linarith
    _ = _ := by
        rw [add_div, mul_div_cancel_left₀ _ hd.ne', normalizedLogNormSum]

private theorem cubic_poly_le_thousand_cube (g : ℕ) :
    2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ 1000 * g * g * g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · nlinarith [Nat.mul_le_mul hg hg]

open scoped Classical in
theorem square_product_pair_bound : SquareProductBoundFromPrimeSupport := by
  intro G G' hG hCountable g F _ _ M p q hM hMg hp hq hpg hpqProp z w hzNe28 hwq hsq
  set Y : Finset F := Finset.univ.image p ∪ Finset.univ.image q ∪
    Finset.univ.image (fun idxPair9 : Fin M × Fin M => p idxPair9.1 - p idxPair9.2) ∪
    Finset.univ.image (fun idxPair9 : Fin M × Fin M => q idxPair9.1 - q idxPair9.2) with hY
  have hLogTwoLeOne : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hHeightLe : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at hy
    rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
    · linarith [hpg i, ht_nonneg (p i)]
    · linarith [hpqProp i, ht_nonneg (q i)]
    · linarith [ht_sub_le (p i) (p j), hpg i, hpg j]
    · linarith [ht_sub_le (q i) (q j), hpqProp i, hpqProp j]
  obtain ⟨S, hS, hunit⟩ := hCountable F Y (2 * g + 1) hHeightLe
  have hUnitOutside {y : F} (hy : y ∈ Y) {v : HeightOneSpectrum (𝓞 F)} (hWitness : v ∉ S) :
      v.valuation F y ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · exact (hunit v hWitness y hy hy0).le
  have hsep : ∀ v ∉ S, IsIntegralSeparatedPair v p q := fun v hWitness =>
    ⟨fun i => hUnitOutside (by simp [hY]) hWitness, fun i => hUnitOutside (by simp [hY]) hWitness,
      fun i j hij => hunit v hWitness _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inl (Or.inr ⟨i, j, rfl⟩))
        (sub_ne_zero.2 (hp.ne hij)),
      fun i j hij => hunit v hWitness _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inr ⟨i, j, rfl⟩)
        (sub_ne_zero.2 (hq.ne hij))⟩
  have hcard : Y.card ≤ 2 * g + 2 * g ^ 2 := by
    have h1 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q ∪
      Finset.univ.image (fun idxPair9 : Fin M × Fin M => p idxPair9.1 - p idxPair9.2))
      (Finset.univ.image (fun idxPair9 : Fin M × Fin M => q idxPair9.1 - q idxPair9.2))
    have h2 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q)
      (Finset.univ.image (fun idxPair9 : Fin M × Fin M => p idxPair9.1 - p idxPair9.2))
    have h3 := Finset.card_union_le (Finset.univ.image p) (Finset.univ.image q)
    have hp' := (Finset.card_image_le (s := Finset.univ) (f := p)).trans_eq (Finset.card_fin M)
    have hq' := (Finset.card_image_le (s := Finset.univ) (f := q)).trans_eq (Finset.card_fin M)
    have hpp : (Finset.univ.image fun idxPair9 : Fin M × Fin M => p idxPair9.1 - p idxPair9.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have hDiffCard : (Finset.univ.image fun idxPair9 : Fin M × Fin M => q idxPair9.1 - q idxPair9.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have hMMLe : M * M ≤ g ^ 2 := by nlinarith
    rw [hY]
    omega
  have hG' : 2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ G' g := by
    have h2 := hG.1.thousand_le_iterate g
    have hg2 : g ≤ G^[2] g := hG.1.le_growth_iterate 2 g
    have h3 := hG.1.val_prod_le_add h2 hg2
    have h4 := hG.1.val_prod_le_add h3 (hG.1.le_growth_iterate 3 g)
    have h5 := hG.1.val_prod_le_add h4 (hG.1.le_growth_iterate 4 g)
    exact (cubic_poly_le_thousand_cube g).trans (hG.le h5 (by norm_num))
  have hSLe : normalizedLogNormSum S ≤ G' g := by
    refine hS.trans (le_trans ?_ (Nat.cast_le.2 hG'))
    push_cast
    gcongr
    exact_mod_cast hcard
  exact (pair_support_le_half_heights hM S hsep hzNe28 hwq hsq).trans (by linarith)

end ArithmeticResults.HomogeneousMap
