/- Reading edition
Combines local valuation estimates and propagation across edges to obtain weighted
fourth-power bounds by t¹² or restrict the relevant orders to zero and eight.
-/

import P.Arithmetic.Q.QuadrilateralMaximumPropagation

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : SquareStepGraph D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
variable (C E u θ η t) in
structure QuadrilateralValuationData : Prop extends QuadrilateralCompatibility u C where
  dt : Datum2 E u θ η
  sc : ∃ c : K, c ≠ 0 ∧ E = c • D
  placeOrders : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e
  bs : ∀ m, u m ∈ B ∧ logDerivWronskian E (permutePairs m u) ∈ B
  height_bound_of_offdiag : ∀ i, (∃ c, θ i = ι c) ∧ ∃ c, η i = ι c
  tm : ∀ e m, ∀ x ∈ valuationTestList E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e), ∀ y ∈ valuationTestList E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e), x / y ∈ directionTestSet C e
  two : ∀ x, (C.S x).projectedUnitValuation 2 = t
  exists_period : ∀ x i j, i ≠ j → (C.S x).projectedUnitValuation (θ i - θ j) = 1
  pp : ∀ x i j, (C.S x).projectedUnitValuation (u i) = n746359 (C.S x).projectedUnitValuation u → (C.S x).projectedUnitValuation (u j) = n746359 (C.S x).projectedUnitValuation u →
    (C.S x).projectedUnitValuation (logDerivError E u θ i j) ≤ (C.S x).projectedUnitValuation 2
  hs : ∀ x i j, ∃ (s : F) (k : K), ∀ d, s * s = θ i - θ j ∧ 2 * s * (C.S x).δ d s = η i - η j + 2 * ι k ∧
    ι k ∈ (C.S x).projectedUnitValuation.valuationSubring
  hH : ∀ x, AllCoordinatesMaximal u (C.S x).projectedUnitValuation → ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
    (C.S x).projectedUnitValuation (quadraticSymbol E ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < 1
variable (C E u θ η m) in
structure LocalOrderWitness (e : VertexDirection C) (v : Valuation F Γ) (z : F) (n : ℕ) : Prop where
  pl : IsGeometricValuation K v
  ht : secondaryOrder (v z) = 1
  reg : RegularQuadrilateral E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e) v.valuationSubring
  hd : ∀ g, v (directionDelta C e g) ≤ v g
  hm : secondaryOrder (v (normalizedRatio (permutePairs m u) 0)) = n
  or : n = 0 ∨ 7 ≤ n
  tm : ∀ g ∈ directionTestSet C e, secondaryOrder (W C e g) = secondaryOrder (v g) ∧ (W C e g ≤ 1 → v g ≤ 1)
  ok : withinBounds u m v
  ord : normalizedCoordOrder v u m = n
namespace QuadrilateralValuationData
variable (h : QuadrilateralValuationData E u θ η C t)
include h
theorem test_element_mem_direction_set (e : VertexDirection C) (m : Fin 4) {x : F} (hx : x ∈ valuationTestList E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e)) : x ∈ directionTestSet C e := by
  simpa using h.tm e m x hx 1 (by simp [valuationTestList])
theorem constant_mem {σ : Type} [SetLike σ F] {O : σ} (a : ∀ c, ι c ∈ O) (m i : Fin 4) : permutePairs m θ i ∈ O ∧ permutePairs m η i ∈ O := by
  obtain ⟨⟨c, e⟩, c', e'⟩ := h.height_bound_of_offdiag (permutePairs m id i)
  rw [permute_apply_eq_index θ, permute_apply_eq_index η, e, e']
  exact ⟨a c, a c'⟩
theorem exists_definableMapFamily_of_withinBounds {e : VertexDirection C} (a : withinBounds u m (W C e)) {v : Valuation F Γ} (b : agreesWithPlaceOn (C.S e.1) (C.q e.1 e.2) (directionTestSet C e) e.2 v) :
    ∃ z n, LocalOrderWitness E u θ η C m e v z n := by
  obtain ⟨valuation_second_log_deriv_diff_eq_one, ⟨z, b2⟩, first_index_card_le_two_pow_T, first_construction_cost_le_size, first_size_le_two_pow_T⟩ := b
  have ok : withinBounds u m v := fun i hi => maximal_of_ratio_bounds_transfer h.ne (fun i j => (first_size_le_two_pow_T _ (h.mem_roots_map_of_eval_eq_zero e i j)).2) (a i hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((valuation_le_one_iff_order_nonneg2 valuation_second_log_deriv_diff_eq_one).1 (ok.normalized_ratio_properties h.ne).1)
  have o : normalizedCoordOrder v u m = n := by
    rw [← hn, DiophantineExamples.normalizedCoordOrder, ← ok _ (permuted_index_ne_of_ne_zero (i := 3) (by decide)), ← valuation_order_div3 (h.ne _) (h.ne _), ok.normalizedRatio, permute_index_zero, map_div₀,
      ok _ (permuted_index_ne_of_ne_zero (i := 3) (by decide))]
  obtain ⟨c, -, hc⟩ := h.sc
  refine ⟨z, n, valuation_second_log_deriv_diff_eq_one, b2, ⟨h.dt.permutePairs m, fun g hg => ?_, fun g hg => (first_construction_cost_le_size g).1.trans hg,
    fun i hi => ⟨(ok.valuation_normalized_ratio_eq_one_of_ne_zero h.ne hi).le, inv_mem_valuation_subring_of_eq_one (ok.valuation_normalized_ratio_eq_one_of_ne_zero h.ne hi)⟩, h.constant_mem (algebra_map_mem_valuation_subring2 valuation_second_log_deriv_diff_eq_one) m, by simpa using natCast_inv_mem_valuationSubring valuation_second_log_deriv_diff_eq_one 7⟩,
    fun g => (first_construction_cost_le_size g).1, hn, ?_, first_size_le_two_pow_T, ok, o⟩
  · rw [hc]; exact smul_derivation_mem_valuationSubring valuation_second_log_deriv_diff_eq_one first_index_card_le_two_pow_T c g hg
  · have := h.placeOrders v valuation_second_log_deriv_diff_eq_one ⟨z, b2⟩ m
    rw [o] at this
    omega
theorem fin {e : VertexDirection C} (a : withinBounds u m (W C e)) {f : F} (hf : f ∈ directionTestSet C e)
    (hR : ∀ R : Subalgebra K F, RegularQuadrilateral E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e) R → normalizedRatio (permutePairs m u) 0 ∈ R ∧ (normalizedRatio (permutePairs m u) 0)⁻¹ ∈ R → (logDerivWronskian E (permutePairs m u))⁻¹ ∈ R → f ∈ R)
    (hWitness : ∀ v z n, LocalOrderWitness E u θ η C m e v z n → v f ≤ 1) : (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e f) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b⟩
  · have g : ∀ i, normalizedRatio (permutePairs m u) i ∈ R ∧ (normalizedRatio (permutePairs m u) i)⁻¹ ∈ R := fun i => by
      rw [normalizedRatio, inv_div, div_neg, div_eq_mul_inv, div_eq_mul_inv, permute_apply_eq_index u m i, permute_apply_eq_index u m 3]
      exact ⟨mul_mem (neg_mem (r1 _ (h.bs _).1).1) (r1 _ (h.bs _).1).2,
        neg_mem (mul_mem (r1 _ (h.bs _).1).1 (r1 _ (h.bs _).1).2)⟩
    obtain ⟨c, -, hc⟩ := h.sc
    refine (r2 f (hR R ⟨h.dt.permutePairs m, fun g hg => ?_, fun g hg => (r2 g hg).2.1, fun i _ => g i,
      h.constant_mem R.algebraMap_mem m, ?_⟩ (g 0) (r1 _ (h.bs m).2).2)).2.2.2
    · rw [hc, Derivation.smul_apply]; exact R.smul_mem (r2 g hg).1 c
    · have := R.algebraMap_mem (7 : K)⁻¹
      rwa [map_inv₀, map_ofNat] at this
  · obtain ⟨z, n, c⟩ := h.exists_definableMapFamily_of_withinBounds a b
    rw [(c.tm f hf).1]; exact (valuation_le_one_iff_order_nonneg2 c.pl).1 (hWitness v z n c)
theorem base_two_pow (x : C.V) (n : ℕ) : (C.S x).projectedUnitValuation (2 ^ n) = t ^ n := by rw [map_pow, h.two]
theorem tod (n : ℕ) : secondaryOrder (t ^ n) = 0 := by rw [← h.base_two_pow C.root, (C.S _).real2]
theorem t_lt_one : t < 1 := (h.two C.root).symm.trans_lt GaussNorm.base_two_lt_one
theorem weight_two_eq_t (e : VertexDirection C) : W C e 2 = t := by
  have := direction_eq_base_on_constants _ e.2 2
  rwa [map_ofNat, h.two] at this
theorem base_permutation_expansion_le_two {x : C.V} (a : withinBounds u m (C.S x).projectedUnitValuation) {i : Fin 4} (hi : i ≠ 0) : (C.S x).projectedUnitValuation (logDerivError E (permutePairs m u) (permutePairs m θ) i 3) ≤ (C.S x).projectedUnitValuation 2 := by
  rw [log_deriv_error_permute]; exact h.pp x _ _ (a _ (permuted_index_ne_of_ne_zero hi)) (a _ (permuted_index_ne_of_ne_zero (by decide)))
theorem local_data_of_ratio_and_error_bounds {x : C.V} (a : withinBounds u m (C.S x).projectedUnitValuation) {y : F} (e : (C.S x).projectedUnitValuation (normalizedRatio (permutePairs m u) 0) = (C.S x).projectedUnitValuation (y ^ 28))
    (b : (C.S x).projectedUnitValuation (y ^ 4 * alternatingLogDeriv E (permutePairs m u)) ≤ (C.S x).projectedUnitValuation 2) : CoordinateFamily E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (C.S x).projectedUnitValuation y :=
  ⟨h.dt.permutePairs m, GaussNorm.base_two_lt_one, (pow_le_one_iff_of_nonneg (a := (C.S x).projectedUnitValuation y) zero_le' (by norm_num : 28 ≠ 0)).1
    (((map_pow _ _ _).symm.trans e.symm).trans_le (a.normalized_ratio_properties h.ne).1), e, a.valuation_normalized_ratio_eq_one_of_ne_zero h.ne (by decide), a.valuation_normalized_ratio_eq_one_of_ne_zero h.ne (by decide),
    fun i j c => by rw [permute_apply_eq_index θ m i, permute_apply_eq_index θ m j]; exact h.exists_period x _ _ (permute_index_ne_of_ne m i j c), h.base_permutation_expansion_le_two a (by decide),
    h.base_permutation_expansion_le_two a (by decide), b⟩
theorem wittFamily_one_of_uniformResidues {x : C.V} (a : AllCoordinatesMaximal u (C.S x).projectedUnitValuation) (m : Fin 4) : CoordinateFamily E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (C.S x).projectedUnitValuation 1 :=
  h.local_data_of_ratio_and_error_bounds (a.within_bounds m) (by rw [a.normalized_ratio_properties h.ne, one_pow, map_one]) (by
    have b : (C.S x).projectedUnitValuation (logDerivError E (permutePairs m u) (permutePairs m θ) 0 3) ≤ (C.S x).projectedUnitValuation 2 := by rw [log_deriv_error_permute]; exact h.pp x _ _ (a _) (a _)
    exact (congrArg (C.S x).projectedUnitValuation (by linear_combination -(h.dt.permutePairs m).error_zero_three_decomposition)).trans_le ((C.S x).projectedUnitValuation.map_add_le
      ((C.S x).projectedUnitValuation.map_sub_le b (h.base_permutation_expansion_le_two (a.within_bounds m) (i := 1) (by decide))) (h.base_permutation_expansion_le_two (a.within_bounds m) (i := 2) (by decide))))
theorem weight_optionIdx_eq_one_of_expansion_le_two (e : VertexDirection C) {i j : Fin 4} (c : i ≠ j) (a : (C.S e.1).projectedUnitValuation (logDerivError E (permutePairs m u) (permutePairs m θ) i j) ≤ (C.S e.1).projectedUnitValuation 2) :
    W C e (logDerivDiff E (permutePairs m u) i j) = 1 := by
  have b := h.exists_period e.1 _ _ (permute_index_ne_of_ne m i j c)
  obtain ⟨⟨c1, e1⟩, -⟩ := h.height_bound_of_offdiag (permutePairs m id i)
  obtain ⟨⟨c2, e2⟩, -⟩ := h.height_bound_of_offdiag (permutePairs m id j)
  rw [logDerivError, permute_apply_eq_index θ m i, permute_apply_eq_index θ m j] at a
  rw [e1, e2, ← map_sub] at a b
  exact (valuation_eq_of_base_sub_lt _ e.2 ((a.trans_lt GaussNorm.base_two_lt_one).trans_eq b.symm)).trans ((direction_eq_base_on_constants _ _ _).trans b)
variable [CharZero F]
theorem t_pos2 : 0 < t := (valuation_pos_of_ne_zero (C.S C.root).projectedUnitValuation two_ne_zero).trans_eq (h.two _)
theorem point2 [IsAlgClosed K] {x : C.V} (a : withinBounds u m (C.S x).projectedUnitValuation) : ∃ y, CoordinateFamily E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (C.S x).projectedUnitValuation y := by
  rcases QuadrilateralCompatibility.all_maximal_or_selected_below_max a with b | b
  · exact ⟨1, h.wittFamily_one_of_uniformResidues b m⟩
  obtain ⟨d⟩ := h.toQuadrilateralCompatibility.nonempty_dir x
  have k := base_le_of_direction_le _ d (h.tod 7) ((h.toQuadrilateralCompatibility.below_max_propagation m).le (fun _ => normalizedRatio (permutePairs m u) 0 * alternatingLogDeriv E (permutePairs m u) ^ 7) (pow_pos h.t_pos2 7).ne' (h.tod 7)
    (fun e => h.test_element_mem_direction_set e m (by simp [valuationTestList])) (fun _ _ _ _ _ => target_matches) (fun e c _ => by
      have c' := h.toQuadrilateralCompatibility.all_coordinates_maximal_of_label_symmetry c
      rw [map_mul, c'.normalized_ratio_properties h.ne, one_mul, map_pow, ← h.two e.1]
      exact pow_le_pow_left' (by simpa using (h.wittFamily_one_of_uniformResidues c' m).hgProfile) 7)
    (fun e c => h.fin (h.hNormHeight2 e m c) (h.test_element_mem_direction_set e m (by simp [valuationTestList])) (fun R r g _ => (r.weighted_forms_mem_of_normalized_ratio_unit g).1) fun v z n c => by
      have := valuation_mul_affine_pow_le_one c.pl c.ht c.reg.standardPencil (c.reg.toDatum2.normalized_ratio_properties 0) c.hm (one_mem _)
        (sub_mem (c.reg.all 2 (by decide)).1 (c.reg.all 1 (by decide)).1) c.or
      rw [c.reg.toDatum2.log_deriv_normalized_ratio] at this
      exact (congrArg v (by rw [alternatingLogDeriv]; ring)).trans_le this) ⟨x, d⟩ (b.of_base2 d))
  obtain ⟨c, hc⟩ := (C.S x).scale (normalizedRatio (permutePairs m u) 0)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 28)
  rw [map_pow] at hc
  refine ⟨_, h.local_data_of_ratio_and_error_bounds a hc (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) zero_le' ?_)⟩
  rw [map_mul, hc, ← map_mul] at k
  rw [h.two, ← map_pow]
  exact (congrArg (C.S x).projectedUnitValuation (by ring)).trans_le k
omit h in
theorem weighted_bound_and_unit_order_eight {e : VertexDirection C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : LocalOrderWitness E u θ η C m e v z n) (hu : ∀ i, u i ≠ 0) :
    v (normalizedRatioWeight (permutePairs m u) * correctedDifferentialForm E (permutePairs m u) (permutePairs m θ) ^ 4) ≤ 1 ∧ (n ≠ 0 → v (normalizedRatioWeight (permutePairs m u) * correctedDifferentialForm E (permutePairs m u) (permutePairs m θ) ^ 4) = 1 → n = 8) := by
  obtain ⟨b, valuation_second_log_deriv_diff_eq_one, b', b2, e1⟩ := c.reg.quadraticCorrection2
  have := lead (X := correctedDifferentialForm E (permutePairs m u) (permutePairs m θ)) c.pl c.ht c.reg.standardPencil (c.reg.toDatum2.normalized_ratio_properties 0) c.hm (c.reg.all 1 (by decide)).1 valuation_second_log_deriv_diff_eq_one b2
    (by rwa [c.reg.toDatum2.log_deriv_normalized_ratio]) c.or
  rw [map_mul, normalizedRatioWeight, map_div₀, map_mul, map_pow, c.ok.valuation_normalized_ratio_eq_one_of_ne_zero hu (i := 1) (by decide), c.ok.valuation_normalized_ratio_eq_one_of_ne_zero hu (i := 2) (by decide), mul_one,
    one_pow, div_one, ← map_mul]
  exact ⟨this.1, this.2.1⟩
theorem ratio_and_inv_integral_of_uniform {e : VertexDirection C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : LocalOrderWitness E u θ η C m e v z n) (a : AllCoordinatesMaximal u (W C e)) :
    normalizedRatio (permutePairs m u) 0 ∈ v.valuationSubring ∧ (normalizedRatio (permutePairs m u) 0)⁻¹ ∈ v.valuationSubring :=
  have b := AllCoordinatesMaximal.normalized_ratio_properties (w := v) (fun i => maximal_of_ratio_bounds_transfer h.ne (fun i j => (c.tm _ (h.mem_roots_map_of_eval_eq_zero e i j)).2) (a i)) h.ne m
  ⟨b.le, inv_mem_valuation_subring_of_eq_one b⟩
theorem levelWeight_bound_or_exponent_zero_or_eight : ((∀ e m, BelowMaximum u m (W C e) → W C e (normalizedRatioWeight (permutePairs m u) * correctedDifferentialForm E (permutePairs m u) (permutePairs m θ) ^ 4) ≤ t ^ 12) ∧
    ∀ x m, withinBounds u m (C.S x).projectedUnitValuation → (C.S x).projectedUnitValuation (normalizedRatioWeight (permutePairs m u) * correctedDifferentialForm E (permutePairs m u) (permutePairs m θ) ^ 4) ≤ t ^ 12) ∨
    ∀ e m, BelowMaximum u m (W C e) → ∀ v z n, LocalOrderWitness E u θ η C m e v z n → n = 0 ∨ n = 8 := by
  refine (h.toQuadrilateralCompatibility.uniform_bound_or_order_eq_zero (fun m => normalizedRatioWeight (permutePairs m u) * correctedDifferentialForm E (permutePairs m u) (permutePairs m θ) ^ 4) (normalizedRatioWeight (permutePairs 0 u) * cubicWronskian E (permutePairs 0 u) ^ 4) (pow_pos h.t_pos2 12).ne' (h.tod 12)
    (fun e m => ⟨h.test_element_mem_direction_set e m (by simp [valuationTestList]), h.test_element_mem_direction_set e 0 (by simp [valuationTestList])⟩) (fun x m a b => ?_)
    (fun e m c => h.fin (h.hNormHeight2 e m c) (h.test_element_mem_direction_set e m (by simp [valuationTestList])) (fun R r g _ => (r.weighted_forms_mem_of_normalized_ratio_unit g).2.2.1)
      fun v z n c => (weighted_bound_and_unit_order_eight c h.ne).1)
    fun e c => h.fin (c.within_bounds 0) (h.test_element_mem_direction_set e 0 (by simp [valuationTestList])) (fun R r g _ => (r.weighted_forms_mem_of_normalized_ratio_unit g).2.1)
      fun v z n k => (k.reg.weighted_forms_mem_of_normalized_ratio_unit (h.ratio_and_inv_integral_of_uniform k c)).2.1).imp_right fun a e m b v z n c => ?_
  · have p := h.wittFamily_one_of_uniformResidues a m
    obtain ⟨s, hs, hNegS⟩ := exists_mul_of_valuation_le p.valuation_pow_mul_log_deriv_error_le_two
    have := p.inv_seven_mem_valuation_subring; have := inv_mem_valuation_subring_of_eq_one p.g2
    have : logDerivDiff E (permutePairs m u) 1 3 ∈ (C.S x).projectedUnitValuation.valuationSubring := p.valuation_first_log_deriv_diff_eq_one.le
    have : normalizedRatio (permutePairs m u) 0 ∈ (C.S x).projectedUnitValuation.valuationSubring := (a.normalized_ratio_properties h.ne m).le
    have : normalizedRatio (permutePairs m u) 1 ∈ (C.S x).projectedUnitValuation.valuationSubring := p.g1.le
    rw [one_pow, one_mul] at hNegS
    have k : (C.S x).projectedUnitValuation (normalizedRatioWeight (permutePairs m u) * (correctedDifferentialForm E (permutePairs m u) (permutePairs m θ) - cubicWronskian E (permutePairs m u)) ^ 4) ≤ t ^ 12 := (valuation_le_of_eq_mul_mem
      (r := normalizedRatio (permutePairs m u) 0 * normalizedRatio (permutePairs m u) 1 * (normalizedRatio (permutePairs m u) 2)⁻¹ ^ 3 * (3 * 7⁻¹ * logDerivDiff E (permutePairs m u) 1 3 * s ^ 2) ^ 4) (by vr)
      (by rw [correctedDifferentialForm, hNegS, normalizedRatioWeight]; ring)).trans_eq (h.base_two_pow x 12)
    rw [h.dt.weighted_wronskian_pow_four_invariant 0, ← h.dt.weighted_wronskian_pow_four_invariant m] at b ⊢
    refine scaled_pow_sub_lt_of_sub_pow_lt _ (k.trans_lt (b.elim (fun c => c.trans_eq ((C.S x).projectedUnitValuation.map_eq_of_sub_lt (scaled_pow_sub_lt_of_sub_pow_lt _ ?_)).symm) id))
    exact ((congrArg (C.S x).projectedUnitValuation (by ring)).trans_le k).trans_lt c
  · exact (Classical.em _).imp_right fun n0 => (weighted_bound_and_unit_order_eight c h.ne).2 n0
      (valuation_eq_one_of_order_eq_zero c.pl (a e m b).1 ((c.tm _ (h.test_element_mem_direction_set e m (by simp [valuationTestList]))).1.symm.trans (a e m b).2))
end QuadrilateralValuationData

end ArithmeticCore.QuadrilateralBound
