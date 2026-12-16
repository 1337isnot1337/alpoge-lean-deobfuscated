/- Reading edition
Combines algebraic frame estimates and period coordinate hypotheses to bound auxiliary
heights in terms of field data, degree and a real parameter.
-/

import P.Shimura.O.OrbitFieldsAndDiscriminantBounds
import P.SpecialPoints.I.IntegralSizeFromCongruenceRepresentatives

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.Z
open PureShimura2 PureShimura2.Z PureShimura2.H PureShimura2.Z.logT MvPolynomial
open Siegel2.F (AlgNumbers definingIdealOver embed2)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)
theorem log_height_scale_comp_le {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : integerLogHeight (hxPolar F) (F R) ≤ integerLogHeight (hxPolar (hxPolar F)) R := by
  have g1 := N.ground_iterate99 g
  have a : F R ≤ hxPolar F R := iterate_mono_left g (j := 1) (by omega) R
  have b : hxPolar F (F R) < hxPolar (hxPolar F) R := ((lt_ack_right 6 _).trans_le ((Function.iterate_one (ack 6) ▸ A_le_of_ground_relation g1 (j := 1) (by omega) _ :
    ack 6 (hxPolar F (F R)) ≤ _).trans (g1.mono (g1.mono a)))).trans_le (iterate_mono_left g1 (j := 3) (by omega) R)
  exact ((g1.mono.iterate _ a).trans (iterate_mono_left g1 (j := hxPolar F (F R) + 1) (b.trans_le (Nat.le_mul_of_pos_left _ (by omega))) R)).trans_eq
    (congrFun (Function.iterate_mul (hxPolar F) 99 _) R)
attribute [local irreducible] A
theorem height_le_of_general_type_bound (level2 : uniformGeneralTypeBound) (h0 : MixedShimura2.Special2.GlobalSections2) (wt : MixedShimura2.Special2.WeightedTensor) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (r2 : InertiaImpliesRamifiedDiscriminant) (ga : GaloisActionOnDomainPoints) (down2 : ShimuraComponentBounds.DiscriminantOfAdjoin) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (polynomial_bezout_preparation : PolynomialBezoutPreparation)
    (height_bound_of_growth_and_placement : FrameProjectionLifting) (bounded_equiv_of_indep_specialization : ClassificationStatement) (pow_bound_le_counting_bound : BoundedPolynomialForIntegrality) (eventual_height_le_epsilon_mul : AuxiliaryHeightSublinear) (plus : ExistsAdaptedTranscendenceBasis) (normalized_theta_chart_bounds : BoundedPointsAndRepresentations) (theta_ratio_bound_of_congruence : ValuativeCongruenceLevel) {D : Datum2} {C : D.ThetaFamilyData} {c F R} (g : MonotoneWithAckermannLowerBound F)
    (fixesLowVectors_iff_dvd : BoundedData C c F R) {y} {k : ComplexSubfield} [NumberField k] {ξ} {r : ℝ} (projectiveNumerator : MixedShimura3.ThetaCoordinatesOver C y k ξ) (hr : MixedShimura2.Special2.LaurentPoly k (errorSubspace C y) r) :
    MixedShimura2.Special2.ht ξ ≤ integerLogHeight (hxPolar F) R * (logRootDiscriminant2 k + r + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  obtain ⟨hi, hξ⟩ := projectiveNumerator
  obtain ⟨hSizeCondition, sz, -⟩ := fixesLowVectors_iff_dvd.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, hModelSpec, ind⟩ := model_bound_of_growth_and_coordinates _ (embed2 (C.θ 3) c₁ y) F^[60] (F^[9] R) (linear_log_le_sq hSizeCondition (iterate_mono_left g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (A_le_of_ground_relation g (by omega) n).trans (iterate_mono_left (j := 1) g (by omega) n)
  have hCardLeR : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := nested_iterate_le_integer_log_height g (hi'.trans (Nat.pow_le_pow_right two_pos hCardLeR))
  have hBaseLeIterate : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (iterate_mono_left g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin hBaseLeIterate
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact iterate_mono_left g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact ack_iterate_le_growth_iterate g t j Y h) (up h')
  have hYEqGZero : Y = G 0 := hG 0
  have hIterateNineGFour : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [hYEqGZero] at pre hBaseLeIterate
  have hRLeG : ∀ j, R ≤ G j := fun j => (iterate_mono_left g (Nat.zero_le 9) R).trans (hBaseLeIterate.trans (up j.zero_le))
  have bG := fun j => linear_log_le_sq hSizeCondition (hRLeG j)
  have cr := fun j => hCardLeR.trans (hRLeG j)
  obtain ⟨_, _, _, l1, -⟩ := fixesLowVectors_iff_dvd.fin 1 one_pos
  have hThetaChartBound := is_type_invariant_mono (normalized_theta_chart_bounds D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((cartan_eq_neg_one le_rfl (Nat.zero_le R) le_rfl).1.trans (A_le_of_ground_relation g (by omega) R))).trans
    ((iterate_mono_left (j := 2) g (by omega) R).trans hBaseLeIterate))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := hThetaChartBound _ _ _ _ (bounded_equiv_of_indep_specialization s _ η I _ (bG 1) (cr 1) pre _ hModelSpec (indep_anti ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (first_index_card_le_two_pow_T C).model.ratIndicator p₀ hp₀
  have hCardTLeR := T.card_le_univ.trans hCardLeR
  obtain ⟨τ, hTauCondition, hTauSpec⟩ := pow_bound_le_counting_bound s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((cartan_eq_neg_one (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.inv2 polynomial_bezout_preparation (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨polynomial_bound_mono2 (prod_X_coeff_bound (bG 0) (cr 0) id (hCardTLeR.trans (hRLeG 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using prod_projective_coords_ne_zero t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.everyAtom.exists_int_lift_of_reduction _ _ _ (bG 1) (cr 1) hThetaChartBound).2.2 τ (fun z a => hTauCondition z (mem_algebraic_numbers_of_bound a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have hProdEqTauProd : ∏ j ∈ T, embed2 (C.θ 3) c₁ p' j = τ (∏ j ∈ T, embed2 (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := one_le_pow_mul_theta_weight hT n' (hProdEqTauProd.trans_ne ((map_ne_zero τ).2 (prod_projective_coords_ne_zero t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact hTauSpec (.inl j)) (by
    rw [hProdEqTauProd, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using hTauSpec (.inr ()))
  obtain ⟨γ, hγ, hGammaRelation⟩ := (fixesLowVectors_iff_dvd.con p' hp').2
  have pr := theta_proportional_under_congruence (first_index_card_le_two_pow_T C) hγ hp'
  have e1 : definingIdealOver AlgNumbers (embed2 (C.θ 3) c₁ (act2 γ p')) = definingIdealOver AlgNumbers (embed2 (C.θ 3) c₁ p₀) := by
    rw [show embed2 (C.θ 3) c₁ (act2 γ p') = embed2 (C.θ 3) c₁ p' from funext (ratio_eq_of_proportional2 pr c₁), e', vanishing_ideal_eq_of_aut_fixing_alg τ hTauCondition]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((cartan_eq_neg_one (scale2 (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((hCardTLeR.trans (hRLeG 2)).trans (le_ack_iterate2 1 _))
    (by omega))) ((hRLeG 2).trans ((le_ack_iterate2 1 _).trans (le_ack_iterate2 1 _))) le_rfl).2.1.trans_eq (by rw [A_apply_A, A_apply_A])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, hBlockCoordinate, p0, hDecompData⟩ := plus D C c F R g fixesLowVectors_iff_dvd _ (action_mem_domain2 hγ hp') c₁ s (G 3) I ((ne_zero_iff_of_proportional3 pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hGammaRelation (by positivity))))
    (pre.of_dist_le2 e1).right_independent_of_basis_change
  replace hBlockCoordinate := hBlockCoordinate.mono hBaseLeIterate
  replace pre := pre.of_dist_le2 (e2.trans e1)
  obtain ⟨L, hLevelSpec⟩ := hBlockCoordinate.lv
  have hBlockEqEmbedding := fun x => PureShimura2.Z.Place2.combinedCoords_level_three (c₀ := c₀) hLevelSpec c₁ x
  have hBlockCompEqEmbedding : (etaOfScale C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = embed2 (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (hBlockEqEmbedding p)
  have pm : FrameReduction (G 2) (etaOfScale C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [FrameReduction, hBlockCompEqEmbedding]
    exact ⟨pre.1, fun j => (polynomial_bezout_preparation s _ _ I _ (bG 1) (cr 1) pre _ (isAlgebraicOverCoords_mono4 ((normalized_theta_chart_bounds D C _ _ _ _ (bG 0) hBlockCoordinate c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := hBlockCoordinate.sz.1
  have hCardSumLeGOne : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (cartan_eq_neg_one (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (PureShimura2.Z.Place2.base_of_canonical L C).model.ratIndicator p hp
  obtain ⟨y', hYAuxCondition, y2, hYAuxSpec⟩ := pm.ext polynomial_bezout_preparation (bG 2) (hCardSumLeGOne.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨polynomial_bound_mono2 (prod_X_coeff_bound (bG 1) hCardSumLeGOne _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact prod_projective_coords_ne_zero t1 p0⟩) height_bound_of_growth_and_placement (K.P.eq_zero_of_zsmul_eq_zero (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := embed2 (C.θ 3) c₁ y) (by rw [hBlockEqEmbedding, combinedVector, e2.trans e1]; exact hModelSpec) (indep_anti ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (level2 D C M _ 𝒜 c₀ L p hp p0).1 y' hYAuxCondition ⟨T', hT', by simpa only [map_prod, eval_X] using hYAuxSpec ()⟩
  have hEq := (hBlockEqEmbedding x).symm.trans y2
  obtain ⟨k', _, hAdjointPairs, hKAddTwo, hLower⟩ := MixedShimura3.R.xLeft.exists_bounded_coordinate_field wt f1 r2 ga K.everyAtom.kerFixedField theta_ratio_bound_of_congruence down2 (bG 20) (hBlockCoordinate.mono (up (by omega))) hi hr hx (proportional_of_div_eq n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun hEq c₁).symm.trans (by rw [embed2, u, div_zero])))) (congrFun hEq))
  obtain ⟨h, Ξ, m, l, e, B, b, hDecompData⟩ := hDecompData
  have key := eventual_height_le_epsilon_mul s _ _ _ _ (bG 13) (hCardSumLeGOne.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, hAdjointPairs c₀ j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (hBlockEqEmbedding p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (cartan_eq_neg_one (hRLeG 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq hIterateNineGFour), hDecompData⟩ hYAuxCondition (indep_iff_indep_complex_coe.2 (by
        rw [← y2] at ind; exact indep_anti ind (st 8 13 (by omega) (by omega)))) fun z a => hKAddTwo z (algebraic_bound_mono a (st 7 13 (by omega) le_rfl))
  have n1 : Fintype.card (Fin (C.r 3)) ^ 2 * (A 70 (G 13) * A 32 (G 20)) ≤ integerLogHeight (hxPolar F) R := ((Setup6.segmentProfile (j := 1) (bG 24)
    (Setup6.scale2 (j := 0) (bG 24) (Setup6.standardProductBasis (cr 24)) (Setup6.constantLift (bG 24) (by decide))) (Setup6.segmentProfile (j := 0) (bG 24)
      (Setup6.standardProductBasis (st 8 13 (by omega) (by omega))) (Setup6.standardProductBasis (st 4 20 (by omega) le_rfl)))).trans (st 1 24 (by omega) le_rfl)).trans fin
  refine (((h0.1 _ (embed2 (C.θ 3) c₁ y)).2.2.2 k ξ (fun z => div_ne_zero n₁ n₁ (congrFun z c₁))
    fun i => (hξ i).trans (div_div_div_cancel_right₀ n₁ _ _).symm).2.trans (mul_le_mul_of_nonneg_left (((congrArg projectiveHeight y2).ge.trans key).trans
      (mul_le_mul_of_nonneg_left hLower (Nat.cast_nonneg _))) (sq_nonneg _))).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 n1) (add_nonneg (add_nonneg (PureShimura2.Z.SizeAtMost2.discriminantTerm_nonneg k) (MixedShimura3.R.xLeft.placeBound_nonneg hr)) (sq_nonneg _))))
  push_cast
  ring
theorem assemble_auxiliary_height_bound (wt : MixedShimura2.Special2.WeightedTensor) (o : everyAtom.CompatibilityConditions) : ShimuraComponentBounds.HeightFromDiscriminant := fun down2 F S g _ fixesLowVectors_iff_dvd D R sd y k _ ξ t p w => by
  obtain ⟨c, h⟩ := fixesLowVectors_iff_dvd D R sd
  have defectIdeal := K.SupportingConsequences.defectIdeal K.everyAtom.polynomial_matrix_degree_bounds K.everyAtom.kerFixedField K.everyAtom.coordinate_height_transfer K.everyAtom.complex_equivalence_extension K.everyAtom.complex_fiber_witnesses
  have level2 := logT.level2 o.cn o.height_bound_of_offdiag o.a2 PureShimura2.Z.A.galois_invariant_mem_definingIdeal (logT.is_galois_of_algebraic_alg_closed o.hk o.pc)
  have sp := EqualityExpansion.height_bound_of_growth_and_placement o.p1 o.p2
  have eq := BoundedRatios.polynomial_bezout_preparation o.p1 o.p2 o.hStep16
  have hComposite := Estimates32.relation_ideal_bounded_generators defectIdeal o.f1 o.a2 o.p1 o.hStep16
  exact (height_le_of_general_type_bound level2 o.h0 wt o.g1 PureShimura2.Z.A.inertia_prime_dvd_discriminant (logT.is_galois_of_algebraic_alg_closed o.hk o.pc) down2 (EqualityExpansion.evaluationProof o.idealUnit) eq sp (BoundedRatios.bounded_equiv_of_indep_specialization o.p1 o.p2 o.hStep16 sp) (Estimates32.pow_bound_le_counting_bound o.a2 o.p1 o.p2)
    (FrameHeightCriterion.frame_height_criterion_of_decay o.h0 o.f1 o.p1 o.hStep16 o.extendModuli Morphism3.htBound6 eq sp (ValuationComparisonTransfer.valuation_transfer_of_grid_decay o.idealUnit o.a2 o.f1 o.p1)
      (ValuationRingEtaleCharts.etale_charts_of_grid_decay o.f1 (IndexBound.transfer_of_complex_extension_inputs hComposite defectIdeal K.everyAtom.polynomial_matrix_degree_bounds K.everyAtom.complex_equivalence_extension) hComposite) Estimates32.abs2 (Estimates32.finite_generic_specializations o.p1 o.hStep16))
    (Place2.of_auxiliary_inputs o.hFinMod o.cn (Lower.normalization_scale (PureShimura2.Z.everyAtom.theta_size_bound o.cn o.height_bound_of_offdiag o.guardedPhi) o.cn) (logT.exists_int_lift_of_reduction o.hFinMod o.ci) (RelationPropagation.local_relation_propagation o.t1 L.bounded_frobenius_prime_holds L.domain_automorphism_properties3 o.analytic_charts_of_domain_properties o.arc_bound_of_chart_properties o.horizontalPoints)
      level2 GeneralizedWronskians.pow GeneralizedWronskians.nonvanishing_wronskian_statement GeneralizedWronskians.wronskian_scaling_ack_bound (PolynomialChartFunctions.zero_estimate_assembly o.cn) ThetaNormalization3.derivative_transfer_holds) ThetaRatiosAndUnitValues.normalized_theta_chart_bounds (ThetaRatiosAndUnitValues.theta_ratio_bound_of_congruence (logT.theta_congruence_up_to_sign o.cn o.height_bound_of_offdiag PureShimura2.Z.A.den PureShimura2.Z.A.hPolar))
    g.toMonotoneWithAckermannLowerBound h p w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (log_height_scale_comp_le g.toMonotoneWithAckermannLowerBound R))
      (add_nonneg (add_nonneg (PureShimura2.Z.SizeAtMost2.discriminantTerm_nonneg k) (MixedShimura3.R.xLeft.placeBound_nonneg w)) (sq_nonneg _)))
end PureShimuraBounds2.Z
