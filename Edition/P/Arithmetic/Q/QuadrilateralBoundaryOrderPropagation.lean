/- Reading edition
Propagates strict valuation bounds from boundary vertices and combines local differential
estimates to restrict compatible place orders to zero or eight.
-/

import P.Arithmetic.Q.QuadrilateralWeightedBoundDichotomy

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F}
  {u θ η : Fin 4 → F} {B : Set F} {T : (F → F) → (F → F) → Set F} {C : SquareStepGraph D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
omit [IsAlgClosed K] [CharZero F] in
theorem BoundaryPropagation.valuation_lt_of_propagation {rowSchedule : C.V → Prop} {A : VertexDirection C → Prop} (R : BoundaryPropagation C rowSchedule A) (f : (F → F) → F) {Y : Γ} (approxPoint : Y ≠ 0)
    (hY : secondaryOrder Y = 0) (hT : ∀ e, f (directionDelta C e) ∈ directionTestSet C e) (hC : ∀ x, ¬ rowSchedule x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).projectedUnitValuation (f ((C.S x).δ d)) →
      (C.S x).projectedUnitValuation (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).projectedUnitValuation (f ((C.S x).δ d)))
    (hB : ∀ e : VertexDirection C, rowSchedule e.1 → A e → W C e (f (directionDelta C e)) < Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e (f (directionDelta C e)))) (e : VertexDirection C) (h : A e) :
    W C e (f (directionDelta C e)) < Y := by
  have k := R.le f approxPoint hY hT (fun x a d d' b c => hC x a d d' b c.le) (fun e a b => base_le_of_direction_le _ _ hY (hB e a b).le) hN
  refine (k e h).lt_of_ne fun z => ?_
  obtain ⟨e', a, b⟩ := (R.top f hY hT hC k).exists_vertex_satisfying_both ⟨h, z⟩
  exact (hB e' a b.1).ne b.2
namespace QuadrilateralValuationData
variable (h : QuadrilateralValuationData E u θ η C t) (hz : ∀ x m, withinBounds u m (C.S x).projectedUnitValuation → (C.S x).projectedUnitValuation (normalizedRatioWeight (permutePairs m u) * correctedDifferentialForm E (permutePairs m u) (permutePairs m θ) ^ 4) ≤ t ^ 12)
include h
omit [IsAlgClosed K] in
theorem base_four_lt_t (x : C.V) : (C.S x).projectedUnitValuation 4 < t := by
  rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h.two]; exact mul_lt_of_lt_one_left h.t_pos2 h.t_lt_one
include hz
omit [IsAlgClosed K] in
theorem valuation_seventh_mul_corrected_le_eight {x : C.V} (a : withinBounds u m (C.S x).projectedUnitValuation) {y : F} (p : CoordinateFamily E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (C.S x).projectedUnitValuation y) :
    (C.S x).projectedUnitValuation (y ^ 7 * correctedDifferentialForm E (permutePairs m u) (permutePairs m θ)) ≤ (C.S x).projectedUnitValuation 8 := by
  have k := hz x m a
  rw [map_mul, normalizedRatioWeight, map_div₀, map_mul, map_pow, p.g1, p.g2, mul_one, one_pow, div_one, p.chainAction, ← map_mul, ← h.base_two_pow x] at k
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le' ?_
  rw [← map_pow, ← map_pow]
  exact ((congrArg (C.S x).projectedUnitValuation (by ring)).trans_le k).trans_eq (congrArg (C.S x).projectedUnitValuation (by norm_num))
omit [IsAlgClosed K] in
theorem base_levelVector_sub_le {x : C.V} (a : withinBounds u m (C.S x).projectedUnitValuation) {y : F} (p : CoordinateFamily E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (C.S x).projectedUnitValuation y) (d d' : (C.S x).Dir) :
    (C.S x).projectedUnitValuation (correctedLogDeriv E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d') 1 - correctedLogDeriv E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d) 1) ≤ t ∧
    (C.S x).projectedUnitValuation (normalizedRatio (permutePairs m u) 0 * (yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d') - yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d)) ^ 4) < t ^ 4 ∧
    (y = 1 → (C.S x).projectedUnitValuation (alternatingWronskianCombination E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d') - alternatingWronskianCombination E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d)) < t) ∧
    (C.S x).projectedUnitValuation (mixedLogDerivDet E (permutePairs m u) ((C.S x).δ d') - mixedLogDerivDet E (permutePairs m u) ((C.S x).δ d)) ≤ t * max 1 ((C.S x).projectedUnitValuation (logDerivDiff E (permutePairs m u) 0 3)) := by
  obtain ⟨c, c0, hc⟩ := h.sc
  obtain ⟨φ, hφ⟩ := exists_derivation_shift_between_dirs (C.S x) d d'
  obtain ⟨a1, a2, a3, hMulLeftLe⟩ := p.shift (h.valuation_seventh_mul_corrected_le_eight hz a p) (δ := (C.S x).δ d) (δ' := (C.S x).δ d') (φ := φ / ι c) fun g => by
    rw [hc, Derivation.smul_apply, Algebra.smul_def, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero _).2 c0)]
    exact hφ g
  rw [h.two] at a1 hMulLeftLe
  refine ⟨a1, ?_, fun z => (a3 z).trans_lt (h.base_four_lt_t x), hMulLeftLe⟩
  rw [map_mul, p.chainAction, ← map_mul, show (28 : ℕ) = 7 * 4 from rfl, pow_mul, ← mul_pow, map_pow]
  exact pow_lt_pow_left₀ (a2.trans_lt (h.base_four_lt_t x)) zero_le' four_ne_zero
theorem det_and_log_diff_are_units {e : VertexDirection C} (a : withinBounds u m (W C e)) : W C e (logDerivWronskian E (permutePairs m u)) = 1 ∧ W C e (logDerivDiff E (permutePairs m u) 1 3) = 1 := by
  obtain ⟨y, p⟩ := h.point2 a.up
  have a1 := h.weight_optionIdx_eq_one_of_expansion_le_two e (by decide) p.p1
  have a3 := h.weight_optionIdx_eq_one_of_expansion_le_two (m := m) e (i := 2) (j := 1) (by decide) ((congrArg (C.S e.1).projectedUnitValuation (by simp only [logDerivError, logDerivDiff]; ring)).trans_le
    ((C.S e.1).projectedUnitValuation.map_sub_le p.p2 p.p1))
  have k : W C e (-(logDerivDiff E (permutePairs m u) 1 3 * logDerivDiff E (permutePairs m u) 2 3 * (logDerivDiff E (permutePairs m u) 2 3 - logDerivDiff E (permutePairs m u) 1 3))) = 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, a1, h.weight_optionIdx_eq_one_of_expansion_le_two e (by decide) p.p2, one_mul, one_mul, ← a3]
    simp only [logDerivDiff, sub_sub_sub_cancel_right]
  exact ⟨((W C e).map_eq_of_sub_lt ((direction_lt_of_base_lt _ _ valuation_order_one5 ((p.valuation_wronskian_error_le_two (h.valuation_seventh_mul_corrected_le_eight hz a.up p)).trans_lt p.two)).trans_eq k.symm)).trans k, a1⟩
omit [IsAlgClosed K] [CharZero F] hz in
theorem valuation_eq_one_of_mem_generatorPencil {e : VertexDirection C} {v : Valuation F Γ} {z f : F} {n : ℕ} (c : LocalOrderWitness E u θ η C m e v z n) (hf : f ∈ valuationTestList E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e))
    {Y : Γ} (approxPoint : Y ≠ 0) (hY : secondaryOrder Y = 0) (a : W C e f = Y) : v f = 1 :=
  valuation_eq_one_of_order_eq_zero c.pl (fun z => approxPoint (by rw [← a, z, map_zero])) ((c.tm _ (h.test_element_mem_direction_set e m hf)).1.symm.trans ((congrArg secondaryOrder a).trans hY))
theorem integrality_and_order_eight_of_unit {e : VertexDirection C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : LocalOrderWitness E u θ η C m e v z n) (a : withinBounds u m (W C e)) :
    directionDelta C e (normalizedRatio (permutePairs m u) 0) / normalizedRatio (permutePairs m u) 0 ∈ v.valuationSubring ∧ v (normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e) ^ 4) ≤ 1 ∧
      (n ≠ 0 → v (normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e) ^ 4) = 1 → n = 8) := by
  have x0 : directionDelta C e (normalizedRatio (permutePairs m u) 0) / normalizedRatio (permutePairs m u) 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero v (c.reg.toDatum2.normalized_ratio_properties 0))]; exact c.hd _
  obtain ⟨r, hr, e0⟩ := exists_mul_of_valuation_le (c.hd (alternatingLogDeriv E (permutePairs m u)))
  obtain ⟨b, valuation_second_log_deriv_diff_eq_one, b', b2, e1⟩ := c.reg.mixedQuadraticCorrection (fun z => by simpa [z] using (h.det_and_log_diff_are_units hz a).1) hr (zero_mem _)
    (by linear_combination e0) x0
  have := lead (X := yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e)) c.pl c.ht c.reg.standardPencil (c.reg.toDatum2.normalized_ratio_properties 0) c.hm (neg_mem c.reg.wronskian_and_corrected_log_deriv_mem.2.1) valuation_second_log_deriv_diff_eq_one b2
    (by rwa [c.reg.toDatum2.log_deriv_normalized_ratio]) c.or
  exact ⟨x0, this.1, this.2.1⟩
omit [IsAlgClosed K] in
theorem levelData_of_labelSymmetry {x : C.V} (a : HasNonconstantReduction u (C.S x)) (m : Fin 4) : ResidueExitData E (C.S x) (permutePairs m u) (permutePairs m θ) (permutePairs m η) (C.q x) := by
  have b := h.toQuadrilateralCompatibility.all_coordinates_maximal_of_label_symmetry a
  have g : ∀ i, normalizedRatio (permutePairs m u) i = -u (permutePairs m id i) / u (permutePairs m id 3) := fun i => by rw [normalizedRatio, permute_apply_eq_index u m i, permute_apply_eq_index u m 3]
  refine ⟨h.wittFamily_one_of_uniformResidues b m, h.valuation_seventh_mul_corrected_le_eight hz (b.within_bounds m) (h.wittFamily_one_of_uniformResidues b m), C.frob x, ?_, fun d => ?_, fun i => ?_, ?_⟩
  · choose s k hk using h.hs x
    exact ⟨fun i => s (permutePairs m id i) (permutePairs m id 3), fun i => k (permutePairs m id i) (permutePairs m id 3), fun d i => by
      rw [permute_apply_eq_index θ m i, permute_apply_eq_index θ m 3, permute_apply_eq_index η m i, permute_apply_eq_index η m 3]; exact hk _ _ d⟩
  · rw [g, g, g]
    exact ⟨h.hH x b d _ _ _ (permute_index_ne_of_ne m _ _ (by decide)) (permute_index_ne_of_ne m _ _ (by decide)) (permute_index_ne_of_ne m _ _ (by decide)),
      h.hH x b d _ _ _ (permute_index_ne_of_ne m _ _ (by decide)) (permute_index_ne_of_ne m _ _ (by decide)) (permute_index_ne_of_ne m _ _ (by decide))⟩
  · obtain ⟨⟨c1, e1⟩, -⟩ := h.height_bound_of_offdiag (permutePairs m id i)
    obtain ⟨⟨c2, e2⟩, -⟩ := h.height_bound_of_offdiag (permutePairs m id 3)
    exact ⟨c1 - c2, by rw [permute_apply_eq_index θ m i, permute_apply_eq_index θ m 3, e1, e2, map_sub]⟩
  · obtain ⟨i, j, -, c⟩ := a
    have k : ∀ m i : Fin 4, permutePairs m id (permutePairs m id i) = i := by decide
    exact ⟨permutePairs m id i, permutePairs m id j, by rw [permute_apply_eq_index u m (permutePairs m id i), permute_apply_eq_index u m (permutePairs m id j), k, k]; exact c⟩
theorem false_of_levelWeight_bound (hw : ∀ e m, BelowMaximum u m (W C e) → W C e (normalizedRatioWeight (permutePairs m u) * correctedDifferentialForm E (permutePairs m u) (permutePairs m θ) ^ 4) ≤ t ^ 12) : False := by
  have N := h.toQuadrilateralCompatibility
  haveI := C.finite
  have d0 := fun x => (N.nonempty_dir x).some
  obtain ⟨x0, slot2, top⟩ := Set.exists_max_image {x | HasNonconstantReduction u (C.S x)}
    (fun x => max t ((C.S x).projectedUnitValuation (alternatingWronskianCombination E u θ η ((C.S x).δ (d0 x))))) (Set.toFinite _) (N.mv.elim fun e a => ⟨e.1, a⟩)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max t ((C.S x0).projectedUnitValuation (alternatingWronskianCombination E u θ η ((C.S x0).δ (d0 x0)))) := ⟨_, rfl⟩
  rw [← hY] at top
  have hTauInv : t ≤ Y := hY ▸ le_max_left _ _
  have approxPoint := h.t_pos2.trans_le hTauInv
  obtain ⟨y, hy⟩ : ∃ y : K, (C.S x0).projectedUnitValuation (ι y) = Y := by
    rcases max_choice t ((C.S x0).projectedUnitValuation (alternatingWronskianCombination E u θ η ((C.S x0).δ (d0 x0)))) with c | c <;> rw [hY, c]
    exacts [⟨2, by rw [map_ofNat, h.two]⟩, ((C.S x0).scale _).imp fun _ z => z.symm]
  have hYOrder : secondaryOrder Y = 0 := by rw [← hy, (C.S x0).real2]
  have hYFourthOrder : secondaryOrder (Y ^ 4) = 0 := by rw [← hy, ← map_pow, (C.S x0).real2]
  have la : ∀ x, HasNonconstantReduction u (C.S x) → ∀ d m,
      (C.S x).projectedUnitValuation (alternatingWronskianCombination E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d) - alternatingWronskianCombination E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).projectedUnitValuation (yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d) - alternatingWronskianCombination E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).projectedUnitValuation (alternatingWronskianCombination E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d)) ≤ Y ∧ (C.S x).projectedUnitValuation (correctedLogDeriv E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d) 1) ≤ Y := fun x a d m => by
    have v := h.levelData_of_labelSymmetry hz a 0
    have valuation_second_log_deriv_diff_eq_one : (C.S x).projectedUnitValuation (alternatingWronskianCombination E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d) - alternatingWronskianCombination E u θ η ((C.S x).δ d)) < t :=
      (v.pt.permuted_delta_det_sub_le_four v.hz (base_derivation_approximation _ d) m).trans_lt (h.base_four_lt_t x)
    have b2 : (C.S x).projectedUnitValuation (alternatingWronskianCombination E u θ η ((C.S x).δ d) - alternatingWronskianCombination E u θ η ((C.S x).δ (d0 x))) < t :=
      (h.base_levelVector_sub_le hz ((N.all_coordinates_maximal_of_label_symmetry a).within_bounds 0) v.pt (d0 x) d).2.2.1 rfl
    have first_index_card_le_two_pow_T := ((C.S x).projectedUnitValuation.map_add_lt valuation_second_log_deriv_diff_eq_one b2).trans_le hTauInv
    rw [sub_add_sub_cancel] at first_index_card_le_two_pow_T
    have first_construction_cost_le_size := (C.S x).projectedUnitValuation.map_add_le first_index_card_le_two_pow_T.le ((le_max_right _ _).trans (top x a))
    rw [sub_add_cancel] at first_construction_cost_le_size
    obtain ⟨first_size_le_two_pow_T, hFirstBound⟩ := (h.levelData_of_labelSymmetry hz a m).corrected_log_deriv_and_y_low_bounds d ((h.two x).trans_le hTauInv) first_construction_cost_le_size
    have hSecondBound := (C.S x).projectedUnitValuation.map_add_lt hFirstBound first_index_card_le_two_pow_T
    rw [sub_add_sub_cancel] at hSecondBound
    exact ⟨first_index_card_le_two_pow_T, hSecondBound, first_construction_cost_le_size, first_size_le_two_pow_T⟩
  have levelA : ∀ {A : VertexDirection C → Prop} (m : Fin 4), BoundaryPropagation C (fun x => HasNonconstantReduction u (C.S x)) A → (∀ e, A e → withinBounds u m (W C e)) →
      ∀ e, A e → W C e (correctedLogDeriv E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e) 1) ≤ Y := fun m R o => R.le (fun δ => correctedLogDeriv E (permutePairs m u) (permutePairs m θ) (permutePairs m η) δ 1) approxPoint.ne' hYOrder
    (fun e => h.test_element_mem_direction_set e m (by simp [valuationTestList])) (fun x _ d d' a b => by
      obtain ⟨z, p⟩ := h.point2 (o _ a).up
      exact ((h.base_levelVector_sub_le hz (o _ a).up p d d').1.trans hTauInv).trans_lt b) (fun e a _ => (la e.1 a e.2 m).2.2.2)
    fun e a => h.fin (o e a) (h.test_element_mem_direction_set e m (by simp [valuationTestList])) (fun R r _ g => r.wronskian_and_corrected_log_deriv_mem.2.2 g) fun v z n c =>
      c.reg.wronskian_and_corrected_log_deriv_mem.2.2 (inv_mem_valuation_subring_of_eq_one (h.valuation_eq_one_of_mem_generatorPencil c (by simp [valuationTestList]) one_ne_zero valuation_order_one5 (h.det_and_log_diff_are_units hz (o e a)).1))
  have rhoLinear := N.all_maximal_propagation.le (fun δ => alternatingWronskianCombination E (permutePairs 0 u) (permutePairs 0 θ) (permutePairs 0 η) δ) approxPoint.ne' hYOrder (fun e => h.test_element_mem_direction_set e 0 (by simp [valuationTestList]))
    (fun x _ d d' a b => (((h.base_levelVector_sub_le hz (a.within_bounds 0).up (h.wittFamily_one_of_uniformResidues (fun i => base_maximal_of_direction_maximal _ d (a i)) 0) d d').2.2.1 rfl).trans_le hTauInv).trans b)
    (fun e a _ => (la e.1 a e.2 0).2.2.1) fun e a => h.fin (a.within_bounds 0) (h.test_element_mem_direction_set e 0 (by simp [valuationTestList]))
      (fun R r g _ => (r.weighted_forms_mem_of_normalized_ratio_unit g).2.2.2.1) fun v z n c => (c.reg.weighted_forms_mem_of_normalized_ratio_unit (h.ratio_and_inv_integral_of_uniform c a)).2.2.2.1
  have hFixedCone : ∀ m x, ¬ HasNonconstantReduction u (C.S x) → ∀ d d', BelowMaximum u m (W C ⟨x, d⟩) →
      Y ^ 4 ≤ (C.S x).projectedUnitValuation (normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d) ^ 4) → (C.S x).projectedUnitValuation (normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d') ^ 4 -
        normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d) ^ 4) < (C.S x).projectedUnitValuation (normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) ((C.S x).δ d) ^ 4) := fun m x _ d d' a b => by
    obtain ⟨z, p⟩ := h.point2 (N.hNormHeight2 _ m a).up
    exact scaled_pow_sub_lt_of_sub_pow_lt _ (((h.base_levelVector_sub_le hz (N.hNormHeight2 _ m a).up p d d').2.1.trans_le (pow_le_pow_left' hTauInv 4)).trans_le b)
  have rootScale := fun m => (N.below_max_propagation m).le (fun δ => normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) δ ^ 4) (pow_pos approxPoint 4).ne' hYFourthOrder
    (fun e => h.test_element_mem_direction_set e m (by simp [valuationTestList])) (fun x a d d' b c => hFixedCone m x a d d' b c.le) (fun e a _ => by
      have := (C.S e.1).projectedUnitValuation.map_add_le (la e.1 a e.2 m).2.1.le ((le_max_right _ _).trans (top _ a))
      rw [sub_add_cancel] at this
      rw [map_mul, (N.all_coordinates_maximal_of_label_symmetry a).normalized_ratio_properties h.ne, one_mul, map_pow]; exact pow_le_pow_left' this 4)
    fun e a => h.fin (N.hNormHeight2 e m a) (h.test_element_mem_direction_set e m (by simp [valuationTestList]))
      (fun R r g _ => (r.weighted_forms_mem_of_normalized_ratio_unit g).2.2.2.2.1 fun z => by simpa [z] using (h.det_and_log_diff_are_units hz (N.hNormHeight2 e m a)).1)
      fun v z n c => (h.integrality_and_order_eight_of_unit hz c (N.hNormHeight2 e m a)).2.1
  obtain ⟨e0, m, s0, hK6⟩ : ∃ (e : VertexDirection C) (m : Fin 4), BelowMaximum u m (W C e) ∧ W C e (normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e) ^ 4) = Y ^ 4 := by
    obtain ⟨L, hL⟩ : ∃ L, L = alternatingWronskianCombination E u θ η ((C.S x0).δ (d0 x0)) * ι y⁻¹ := ⟨_, rfl⟩
    have sc : ∀ (w : Valuation F Γ) x, w (ι y) = Y → w (x * ι y⁻¹) = w x / Y := fun w x a => by
      rw [map_inv₀, ← div_eq_mul_inv, map_div₀, a]
    have copyTailWeight := fun d => (direction_eq_base_on_constants (C.S x0) d y).trans hy
    have L1 : (C.S x0).projectedUnitValuation L ≤ 1 := by rw [hL, sc _ _ hy, div_le_one₀ approxPoint, hY]; exact le_max_right _ _
    have hProd5 : ∀ {X}, (C.S x0).projectedUnitValuation (X - alternatingWronskianCombination E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).projectedUnitValuation (X * ι y⁻¹ - L) < 1 :=
      fun a => by rwa [hL, ← sub_mul, sc _ _ hy, div_lt_one₀ approxPoint]
    have topColumn := N.all_coordinates_maximal_of_label_symmetry slot2
    have hMemAux3 : ∀ j, (C.S x0).projectedUnitValuation (normalizedRatio u j) = 1 := (normalized_ratio_and_log_deriv_bounds (h.wittFamily_one_of_uniformResidues topColumn 0)).1
    have val : ∀ d m {X}, withinBounds u m ((C.S x0).w d) → (C.S x0).projectedUnitValuation L = 1 →
        (C.S x0).projectedUnitValuation (X - alternatingWronskianCombination E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w d (normalizedRatio u 0 * normalizedRatio u 1 * normalizedRatio u 2 * L ^ 4) =
          (C.S x0).w d (normalizedRatio (permutePairs m u) 0 * X ^ 4) / Y ^ 4 * (C.S x0).w d (normalizedRatio u (permutePairs m id 3)) ^ 4 := fun d m X a b c => by
      rw [ratio_product_permute h.ne m, map_mul, map_mul, map_mul, map_mul, map_mul, a.valuation_normalized_ratio_eq_one_of_ne_zero h.ne (i := 1) (by decide),
        a.valuation_normalized_ratio_eq_one_of_ne_zero h.ne (i := 2) (by decide), map_pow, map_pow, map_pow, ← valuation_eq_of_base_sub_lt _ d ((hProd5 c).trans_eq b.symm), sc _ _ (copyTailWeight d),
        mul_one, mul_one, div_pow, mul_right_comm, mul_div_assoc]
    have scaleChain : (C.S x0).projectedUnitValuation L < 1 → (C.S x0).projectedUnitValuation (normalizedRatio u 0 * normalizedRatio u 1 * normalizedRatio u 2 * L ^ 4) < 1 := fun a => by
      rw [map_mul, map_mul, map_mul, hMemAux3, hMemAux3, hMemAux3, map_pow, one_mul, one_mul, one_mul]
      exact pow_lt_one₀ zero_le' a four_ne_zero
    have v : ResidueExitData E (C.S x0) u θ η (C.q x0) := h.levelData_of_labelSymmetry hz slot2 0
    obtain ⟨d, i, valuation_second_log_deriv_diff_eq_one, b2, first_index_card_le_two_pow_T⟩ := v.exit ((C.localSpec x0).imp fun _ a => ⟨a.1, a.2.1, fun g normalized_ratio_properties b d =>
        ⟨(a.2.2 g normalized_ratio_properties b d).1, (a.2.2 g normalized_ratio_properties b d).2.1, fun z => z.elim⟩⟩) (y := y⁻¹) (L := L)
      (show (C.S x0).projectedUnitValuation _ ≤ 1 by rwa [sc _ _ hy, div_le_one₀ approxPoint, h.two]) L1
      (by
        rw [hL, sc _ _ hy, sc _ _ hy, div_eq_one_iff_eq approxPoint.ne', div_eq_one_iff_eq approxPoint.ne', h.two, hY]
        exact (max_choice _ _).imp Eq.symm Eq.symm)
      (fun d => hProd5 (la x0 slot2 d 0).1) (fun d a => by
        have a' : ∀ i, (C.S x0).w d (u i) = (C.S x0).w d (u 3) := fun i => by
          have := a i
          rwa [normalizedRatio, map_div₀, Valuation.map_neg, div_eq_one_iff_eq (valuation_pos_of_ne_zero _ (h.ne 3)).ne'] at this
        have un : AllCoordinatesMaximal u (W C ⟨x0, d⟩) := fun i => valuation_eq_max_iff.2 fun j => ((a' j).trans (a' i).symm).le
        refine ⟨L1.lt_or_eq.elim (fun c => (direction_lt_of_base_lt _ d valuation_order_one5 c).le) fun c => ?_, ?_⟩
        · rw [← valuation_eq_of_base_sub_lt _ d ((hProd5 (la x0 slot2 d 0).1).trans_eq c.symm), sc _ _ (copyTailWeight d), div_le_one₀ approxPoint]; exact rhoLinear _ un
        · rw [sc _ _ (copyTailWeight d), div_le_one₀ approxPoint]; exact levelA 0 N.all_maximal_propagation (fun _ z => z.within_bounds 0) _ un)
      fun d => by
        rcases L1.lt_or_eq with c | c
        · exact ⟨3, by
            rw [← map_pow]; exact (DirectionalValuationSystem.direction_lt_of_base_lt9 _ d ((scaleChain c).trans_eq (by rw [map_pow, hMemAux3, one_pow]))).le⟩
        rcases all_maximal_or_exists_below_max ((C.S x0).w d) u with a | ⟨m, a⟩
        · refine ⟨_, (val d 0 (a.within_bounds 0) c (la x0 slot2 d 0).1).trans_le (mul_le_of_le_one_left' ?_)⟩
          rw [div_le_one₀ (pow_pos approxPoint 4), map_mul, a.normalized_ratio_properties h.ne, one_mul, map_pow]
          exact pow_le_pow_left' (rhoLinear ⟨x0, d⟩ a) 4
        · exact ⟨_, (val d m (N.hNormHeight2 ⟨x0, d⟩ m a) c (la x0 slot2 d m).2.1).trans_le
            (mul_le_of_le_one_left' ((div_le_one₀ (pow_pos approxPoint 4)).2 (rootScale m ⟨x0, d⟩ a)))⟩
    rw [normalizedRatio, map_div₀, Valuation.map_neg, div_lt_one₀ (valuation_pos_of_ne_zero _ (h.ne 3))] at valuation_second_log_deriv_diff_eq_one
    have a : BelowMaximum u i (W C ⟨x0, d⟩) := valuation_second_log_deriv_diff_eq_one.trans_le (valuation_le_coordinate_sup _ _ _)
    rw [val d i (N.hNormHeight2 _ i a) (L1.lt_or_eq.resolve_left fun c => first_index_card_le_two_pow_T.not_gt (direction_lt_of_base_lt _ d valuation_order_one5 (scaleChain c)))
      (la x0 slot2 d i).2.1] at first_index_card_le_two_pow_T
    exact ⟨⟨x0, d⟩, i, a, le_antisymm (rootScale i _ a) ((one_le_div₀ (pow_pos approxPoint 4)).1
      (first_index_card_le_two_pow_T.trans (mul_le_of_le_one_right' (pow_le_one' (b2 _) 4))))⟩
  have R := (N.below_max_propagation m).top (fun δ => normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) δ ^ 4) hYFourthOrder (fun e => h.test_element_mem_direction_set e m (by simp [valuationTestList])) (hFixedCone m) (rootScale m)
  have hDenomNeZero : ∀ {e v z n}, LocalOrderWitness E u θ η C m e v z n → BelowMaximum u m (W C e) ∧ W C e (normalizedRatio (permutePairs m u) 0 * yLow E (permutePairs m u) (permutePairs m θ) (permutePairs m η) (directionDelta C e) ^ 4) = Y ^ 4 →
      n = 0 ∨ n = 8 := fun c a => (Classical.em _).imp_right fun n0 => (h.integrality_and_order_eight_of_unit hz c (N.hNormHeight2 _ m a.1)).2.2 n0
    (h.valuation_eq_one_of_mem_generatorPencil c (by simp [valuationTestList]) (pow_pos approxPoint 4).ne' hYFourthOrder a.2)
  have normalized_ratio_properties : ∀ e, BelowMaximum u m (W C e) → W C e (normalizedRatio (permutePairs m u) 0) < 1 := fun e a => ((N.hNormHeight2 e m a).normalized_ratio_properties h.ne).2.2 a
  have hLowerAux5 := R.valuation_lt_of_propagation (fun _ => normalizedRatio (permutePairs m u) 0 * logDerivDiff E (permutePairs m u) 0 3 ^ 8) one_ne_zero valuation_order_one5 (fun e => h.test_element_mem_direction_set e m (by simp [valuationTestList]))
    (fun _ _ _ _ _ a => target_matches (zero_lt_one.trans_le a)) (fun e a b => by
      rw [map_mul, map_pow, h.weight_optionIdx_eq_one_of_expansion_le_two e (by decide) ((normalized_ratio_and_log_deriv_bounds (h.wittFamily_one_of_uniformResidues (N.all_coordinates_maximal_of_label_symmetry a) m)).2 0 (by decide)).1, one_pow, mul_one]
      exact normalized_ratio_properties e b.1)
    fun e a => h.fin (N.hNormHeight2 e m a.1) (h.test_element_mem_direction_set e m (by simp [valuationTestList])) (fun R r g _ => (r.weighted_forms_mem_of_normalized_ratio_unit g).2.2.2.2.2.1) fun v z n c => by
      simpa [c.reg.toDatum2.log_deriv_normalized_ratio] using valuation_mul_affine_pow_le_one c.pl c.ht c.reg.standardPencil (c.reg.toDatum2.normalized_ratio_properties 0) c.hm (one_mem _) (zero_mem _)
        ((hDenomNeZero c a).imp_right Eq.ge)
  have hGeneralAux2 := R.valuation_lt_of_propagation (fun δ => normalizedRatio (permutePairs m u) 0 * mixedLogDerivDet E (permutePairs m u) δ ^ 8) (pow_pos h.t_pos2 8).ne' (h.tod 8) (fun e => h.test_element_mem_direction_set e m (by simp [valuationTestList]))
    (fun x nb d d' a b => by
      have o := (N.hNormHeight2 _ m a.1).up
      obtain ⟨z, p⟩ := h.point2 o
      refine scaled_pow_sub_lt_of_sub_pow_lt _ (lt_of_lt_of_le ?_ b)
      rw [map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (h.base_levelVector_sub_le hz o p d d').2.2.2 8)).trans_lt ?_
      rw [mul_pow, mul_left_comm]
      refine mul_lt_of_lt_one_right (pow_pos h.t_pos2 8) ?_
      rcases max_choice 1 ((C.S x).projectedUnitValuation (logDerivDiff E (permutePairs m u) 0 3)) with c | c <;> rw [c]
      · rw [one_pow, mul_one]; exact (o.normalized_ratio_properties h.ne).2.2 (N.below_maximum_base_of_not_label_symmetry nb a.1)
      · rw [← map_pow, ← map_mul]; exact base_lt_of_all_directions_lt _ d valuation_order_one5 fun d' => hLowerAux5 ⟨x, d'⟩ (R.inner x nb d d' a))
    (fun e a b => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left' (((h.levelData_of_labelSymmetry hz a m).halfSymbol e.2).trans_eq (h.weight_two_eq_t e)) 8)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos h.t_pos2 8) (normalized_ratio_properties e b.1)))
    fun e a => h.fin (N.hNormHeight2 e m a.1) (h.test_element_mem_direction_set e m (by simp [valuationTestList])) (fun R r g _ => (r.weighted_forms_mem_of_normalized_ratio_unit g).2.2.2.2.2.2) fun v z n c => by
      have := valuation_mul_affine_pow_le_one c.pl c.ht c.reg.standardPencil (c.reg.toDatum2.normalized_ratio_properties 0) c.hm (neg_mem (c.reg.all 1 (by decide)).2.2.2)
        (mul_mem (h.integrality_and_order_eight_of_unit hz c (N.hNormHeight2 e m a.1)).1 (c.reg.all 1 (by decide)).1) ((hDenomNeZero c a).imp_right Eq.ge)
      rw [c.reg.toDatum2.log_deriv_normalized_ratio] at this
      exact (congrArg v (by rw [mixedLogDerivDet]; ring)).trans_le this
  have t1 := fun e => h.tm e m 1 (by simp [valuationTestList]) (normalizedRatio (permutePairs m u) 0) (by simp [valuationTestList])
  have fin := R.le (fun _ => 1 / normalizedRatio (permutePairs m u) 0) one_ne_zero valuation_order_one5 t1 (fun _ _ _ _ _ => target_matches)
    (fun e a _ => by rw [map_div₀, (N.all_coordinates_maximal_of_label_symmetry a).normalized_ratio_properties h.ne, map_one, div_one])
    (fun e a => h.fin (N.hNormHeight2 e m a.1) (t1 e) (fun R _ g _ => by rw [one_div]; exact g.2) fun v z n c => by
      have o := N.hNormHeight2 e m a.1
      rcases hDenomNeZero c a with rfl | rfl
      · rw [map_div₀, valuation_eq_one_of_order_eq_zero c.pl (c.reg.toDatum2.normalized_ratio_properties 0) c.hm, map_one, div_one]
      refine ((weighted_y_low_lt_of_order_eight c.pl c.ht c.reg c.hd c.hm (fun x hx y hy b => ?_)
        (h.valuation_eq_one_of_mem_generatorPencil c (by simp [valuationTestList]) one_ne_zero valuation_order_one5 (h.det_and_log_diff_are_units hz o).1) (h.valuation_eq_one_of_mem_generatorPencil c (by simp [valuationTestList]) one_ne_zero valuation_order_one5 (h.det_and_log_diff_are_units hz o).2)
        (h.valuation_eq_one_of_mem_generatorPencil c (by simp [valuationTestList]) (pow_pos approxPoint 4).ne' hYFourthOrder a.2) ((h.weight_two_eq_t e).trans_lt h.t_lt_one) (h.det_and_log_diff_are_units hz o).1 (h.det_and_log_diff_are_units hz o).2
        ((h.weight_two_eq_t e).trans_le hTauInv) ?_ (levelA m (N.below_max_propagation m) (fun e => N.hNormHeight2 e m) e a.1) (by rw [h.weight_two_eq_t]; exact hGeneralAux2 e a)).ne a.2).elim
      · rcases eq_or_ne y 0 with rfl | hyPos
        · rw [map_zero] at b ⊢; exact valuation_pos_of_ne_zero _ (v.ne_zero_iff.1 b.ne')
        · refine lt_of_not_ge fun k => b.not_ge ?_
          have := (c.tm _ (h.tm e m x hx y hy)).2 (by rwa [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero _ hyPos)])
          rwa [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero _ hyPos)] at this
      · have := hw e m a.1
        rw [map_mul, normalizedRatioWeight, map_div₀, map_mul, map_pow, o.valuation_normalized_ratio_eq_one_of_ne_zero h.ne (i := 1) (by decide), o.valuation_normalized_ratio_eq_one_of_ne_zero h.ne (i := 2) (by decide),
          mul_one, one_pow, div_one, ← map_mul] at this
        rwa [h.weight_two_eq_t]) e0 ⟨s0, hK6⟩
  rw [map_div₀, map_one, div_le_one₀ (valuation_pos_of_ne_zero _ ((h.dt.permutePairs m).normalized_ratio_properties 0))] at fin
  exact fin.not_gt (normalized_ratio_properties e0 s0)
omit hz in
theorem second_joint_eq_zero_or_eight {e : VertexDirection C} {v : Valuation F Γ} (b : agreesWithPlaceOn (C.S e.1) (C.q e.1 e.2) (directionTestSet C e) e.2 v) (i : Fin 4) :
    normalizedCoordOrder v u i = 0 ∨ normalizedCoordOrder v u i = 8 := by
  by_cases a : BelowMaximum u i (W C e)
  · obtain ⟨z, n, c⟩ := h.exists_definableMapFamily_of_withinBounds (h.hNormHeight2 e i a) b
    have := h.levelWeight_bound_or_exponent_zero_or_eight.resolve_left (fun k => h.false_of_levelWeight_bound k.2 k.1) e i a v z n c
    rw [c.ord]; omega
  · left
    rw [normalizedCoordOrder, maximal_of_ratio_bounds_transfer h.ne (fun i j => (b.2.2.2.2 _ (h.mem_roots_map_of_eval_eq_zero e i j)).2) (le_antisymm (valuation_le_coordinate_sup _ _ _) (not_lt.1 a)), sub_self]
end QuadrilateralValuationData

end ArithmeticCore.QuadrilateralBound
