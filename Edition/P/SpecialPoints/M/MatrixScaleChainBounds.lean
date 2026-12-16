/- Reading edition
Bounds shifted matrices, the identity, determinants of variable matrices, matrix products
and level steps along a scale chain, then proves bounded points, conjugator pairs and
retractions.
-/

import P.SpecialPoints.N.NumberFieldHeightBounds
import P.PureShimura.S.SmallParameterAvoidingEigenvaluePowers
import P.PureShimura.P.ProductLiftOfDeterminantOneMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2
open PureShimura2 Matrix Finset AlgebraicHeight K K.P
open PureShimura2.LieFrameReduction hiding Condition CoordStepRel productCoeff firstRadius logT

section
variable {S : K.Sc} {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {M N : weights5 ι}
theorem shifted_matrix_bounded {r : ℕ} {A : IntSquareMatrix r} {ϖ v : IntVector r} {s : Finset (IntVector r)} {col} : Condition (S.affineLineGrading j) (translationSum A ϖ s col v) := fun p q => by
  rw [translationSum, of_apply]
  split_ifs
  exacts [height_bound_of_mul_fourth_pow_eq_one (S.exists_model_with_given_periods j) 1 (by omega) (by rw [signMatrix, show ∀ z : ℂ, z ^ 4 = z * z * (z * z) from fun z => by ring, neg_one_zpow_mul_self3]; simp), hUnitPoint]
omit [Fintype ι] in
theorem bounded_one4 : Condition (S.affineLineGrading j) (1 : weights5 ι) := fun p q => by rw [one_apply]; split_ifs; exacts [weight_one, hUnitPoint]
theorem det_generic_matrix_size_le {σ : Type} [Fintype σ] (a : Fintype.card σ ≤ S.affineLineGrading 1) (b : Fintype.card ι ≤ S.affineLineGrading 1) (f : ι → ι → σ) {R : ℕ} (l : S.affineLineGrading 4 ≤ R) :
    SizeAtMost2 R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
  have : PureShimuraBounds2.productCoeff R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
    rw [det_apply']
    refine permutation_expansion_mono (poly_bound_sum_monomials (R := S.affineLineGrading 3) ?_ fun e _ => permutation_expansion_mono (boundedPoly_mul (R := S.affineLineGrading 2) (a.trans S.up) ?_ (permutation_expansion_mono (boundedPoly_prod a b
      fun i _ => poly_bound_X (eq_zero_of_zsmul_eq_zero (S.exists_model_with_given_periods 1)) _) (S.intStep 1 8)) (eq_zero_of_zsmul_eq_zero (S.exists_model_with_given_periods 2))) (S.intStep 2 8)) ((S.intStep 3 4).trans l)
    · rw [card_univ, Fintype.card_perm]
      exact ((Nat.factorial_le b).trans (factorial_le_tensorPow _)).trans ((S.intStep 1 1).trans S.up)
    · rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
      exact boundedPoly_C (of_int_cast_abs_le (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; exact Int.ofNat_le.2 (eq_zero_of_zsmul_eq_zero (S.exists_model_with_given_periods 2))) (eq_zero_of_zsmul_eq_zero (S.exists_model_with_given_periods 2)))
  exact ⟨this.1, fun m => by simpa using ((EqualityExpansion.algebraic_height_properties R _ (height_bound_map (Int.castRingHom ℂ) (this.2 m))).2.2.2.2.2.2 _ (Rat.cast_intCast _).symm).2⟩
variable (c : ∀ j, #(univ : Finset ι) ≤ S.affineLineGrading j)
include c
omit [DecidableEq ι] in
theorem mul_bounded2 (a : Condition (S.affineLineGrading j) M) (b : Condition (S.affineLineGrading j) N) : Condition (S.affineLineGrading (j + 2)) (M * N) := fun p q => scaleChain (c _) fun k _ => segmentProfile (a p k) (b k q)
theorem level_step_bounded {d : ℝ} {u : ℚ} (a : flagWeightsSatisfy (S.affineLineGrading 6) (d : ℂ)) (b : flagWeightsSatisfy (S.affineLineGrading 6) (u : ℂ)) (y : Condition (S.affineLineGrading 6) M) : Condition (S.affineLineGrading 12) (levelStepCount d u M) := fun p q =>
  bracket2 (j := 11) (bounded_one4 p q) (segmentProfile (j := 10) (segmentProfile (j := 9) (up (segmentProfile (natCast_has_bounded_annihilator (c := 2) (eq_zero_of_zsmul_eq_zero (S.exists_model_with_given_periods _))) b)) (bounded_inv (bracket2 (j := 8) weight_one (segmentProfile (j := 7) (up a)
    (weight_pow b (eq_zero_of_zsmul_eq_zero (S.exists_model_with_given_periods _))))))) (bracket2 (j := 9) (up (y p q)) (segmentProfile (j := 8) (up b) (mul_bounded2 c y y p q))))
end
variable {F G : Sc}
theorem normalized_theta_chart_bounds (hG : DominatesIterates F G) : BoundedPointsAndRepresentations G := by
  intro r A ϖ s col E η μ w hη _ R b l
  have hEtaNe4 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c : #s ≤ G R := (card_le_card_of_injOn (t := Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (wt A ϖ) (fun m a =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (w.rowSchedule m a i))) fun m _ m' _ e => sub_eq_zero.1 (by_contra fun d => by
      have := w.pos _ d
      rw [mulVec_sub, ← w.vecMul_eq_mulVec2, ← w.vecMul_eq_mulVec2, sub_right_injective e, sub_self, dotProduct_zero] at this
      exact this.false)).trans (le_trans (by simp) ((twice_pow_le (a := 3) ((eq_zero_of_zsmul_eq_zero b).trans (Nat.le_add_right _ _))
        (l.trans (Nat.le_add_right _ _))).trans (((scaleOfGrowthBound hG.1 b).intStep 0 1).trans (fin hG b 1))))
  refine ⟨c, fun p a i => ?_, fun I I' β t i => ?_⟩
  · obtain ⟨u, v⟩ := w.indicator2 (P := fun m => (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ #{m' ∈ s | ∑ i, m' i < ∑ i, m i}) (by simp) (fun m a i _ k =>
      ⟨fun j => add_nonneg (k.1 j) (by rw [Pi.single_apply]; split_ifs <;> simp), by
        have e : ∑ j, (m + Pi.single i 1 : IntVector r) j = ∑ j, m j + 1 := by simp [sum_add_distrib]
        rw [e]
        exact k.2.trans_lt (Int.ofNat_lt.2 (card_lt_card ⟨monotone_filter_right _ fun _ _ h => by omega,
          fun h => (mem_filter.1 (h (mem_filter.2 ⟨a, by omega⟩))).2.false⟩))⟩) p a
    rw [abs_of_nonneg (u i)]
    exact (single_le_sum (fun j _ => u j) (mem_univ i)).trans (v.trans (Int.ofNat_le.2 ((card_filter_le _ _).trans c)))
  clear c
  obtain ⟨-, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, -⟩ := t.nd i
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.isAlgebraicOverCoords_single (g1 a)
  refine ⟨_, A.submatrix g g, fun a => translationSum A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a),
    fun a => shifted_matrix_bounded (S := scaleOfGrowthBound hG.1 b) (j := 0), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.shift_single_ne_zero _, shift_entries_mem_field E, ?_, fun τ => by rw [shift_commutator_weight, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.mulSupported_bracket_closed, fun a => w.exists_local_minimal_denominator.1.2 _ (g1 a)⟩,
    fun W h => w.exists_local_minimal_denominator.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [shift_conjTranspose_eq_transpose, weightDiagonal_mul_shift_transpose hEtaNe4, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [hEtaNe4]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.monoElt (re a) (re b).neg2 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.shiftedX_transpose, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.shift_commutator_eq_diagWeight (re b), w.HasEqualityFactorization, w.expTwoPiIDeriv, Int.cast_smul_eq_zsmul]
    simp

theorem liftArgumentPerm (hG : DominatesIterates F G) : BoundedConjugatorPairRanked G := by
  intro r A ϖ s col E η μ w hη rowSchedule R I I' β π hLowerBound36 _ basisLinearCombination hR t
  classical
  have hEtaNe4 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : IntVector r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => translationSum A ϖ s col b - (c b : ℂ) • (translationSum A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [LieFrameReduction.prod_neg_one_pow_eq_pow_sum, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.liftArgumentPerm b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.shift_mul_transpose_projections (t.liftArgumentPerm b m).1
  have scaled_C_zero_add_beta_le_C_zero_aux : ∀ b ∈ β, translationSum A ϖ s col b * ((translationSum A ϖ s col b)ᵀ * translationSum A ϖ s col b) = translationSum A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, blockProjectionMatrix, diagonal_mul_shift_comm (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.liftArgumentPerm b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have cubic_constant_bound_le_n : ∀ b ∈ β, (translationSum A ϖ s col b)ᵀ * (translationSum A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • degree4 fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, cubic_constant_bound_le_n b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, blockProjectionMatrix, blockProjectionMatrix, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.liftArgumentPerm b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have hYCube : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (scaled_C_zero_add_beta_le_C_zero_aux b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, scaled_C_zero_add_beta_le_C_zero_aux b m, cubic_constant_bound_le_n b m, d, ← mul_assoc (translationSum A ϖ s col b) (translationSum A ϖ s col b),
      ← mul_assoc (translationSum A ϖ s col b)ᵀ (translationSum A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have hYCommute : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, LieFrameReduction.firstRadius A I u → LieFrameReduction.firstRadius A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (translationSum A ϖ s col u) (translationSum A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.monoElt a a' (by omega)).trans (by simp [e]))
    have e := (t.liftArgumentPerm b m).2.2.2 b' m' n
    have a := (t.liftArgumentPerm b m).1
    have a' := (t.liftArgumentPerm b' m').1
    simp only [Y, w.shiftedX_transpose]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.neg2 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.neg2 a' (by simp [e])).sub_right (((k _ _ a.neg2 a'.neg2 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have hEntriesMul : ∀ {M N : weights5 s}, IsIntegralMatrix2 E M → IsIntegralMatrix2 E N → IsIntegralMatrix2 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have hEntriesOne : IsIntegralMatrix2 E (1 : weights5 s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let S := ackScale 0 hLowerBound36
  have cs : ∀ j, #(univ : Finset s) ≤ S.affineLineGrading j := fun j => (card_univ.trans (Fintype.card_coe s)).trans_le (basisLinearCombination.trans (S.up j.zero_le))
  have : Nonempty s := ⟨⟨0, w.z.1⟩⟩
  choose! pp qq hpq2 using fun b (m : b ∈ β) => w.modularAction (t.liftArgumentPerm b m).1
  have hGradingLe : S.affineLineGrading (12 + 2 * #β) ≤ G R := by
    have a : #β ≤ #((univ : Finset s) ×ˢ (univ : Finset s)) := card_le_card_of_injOn (fun b => (pp b, qq b)) (fun _ _ => by simp)
      fun b m b' m' e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact add_left_cancel ((hpq2 b m).symm.trans (by rw [e1, e2, hpq2 b' m']))
    rw [card_product] at a
    have a' := a.trans (val_prod_le_add (x := R) (cs 0) (cs 0))
    have b1 : 65536 ≤ scale2 R := hLowerBound36.trans (scale_le_level_bound R)
    have b2 := scale_le_level_bound R
    exact (ack_iterate_le_ack_succ_add 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : R + (12 + 2 * #β) ≤ 4 * scale2 R) ((val_prod_le_add (a := 4) (by omega) le_rfl).trans
      ((scaleOfGrowthBound hG.1 hLowerBound36).intStep 0 2)))).trans ((leading_block_matrix_bound hG.1 _).trans (((scaleOfGrowthBound hG.1 hLowerBound36).succ_of_scale_by_q 1).ge.trans (fin hG hLowerBound36 2))))
  have sY : ∀ b ∈ β, ∀ u : ℚ, (∃ k ≤ 80 * (Fintype.card s * Fintype.card s), (u : ℂ) = k) →
      Condition (S.affineLineGrading 12) (levelStepCount (c b) u (Y b)) ∧ Condition (S.affineLineGrading 12) (levelStepCount (c b) u (-Y b)) := fun b m u ⟨k, k1_2, k2⟩ => by
    have e : (c b : ℂ) = (∏ i, (η i : ℂ) ^ (pp b).1 i) * (∏ i, (η i : ℂ) ^ (qq b).1 i)⁻¹ := by
      simp only [c, hpq2 b m, Pi.add_apply, zpow_add₀ (hEtaNe4 _), prod_mul_distrib, mul_inv,
        mul_inv_cancel_left₀ (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero ((pp b).1 i) (hEtaNe4 i))]
      push_cast; rfl
    have c1 : flagWeightsSatisfy (S.affineLineGrading 1) (c b : ℂ) := by rw [e]; exact segmentProfile (j := 0) (hR (pp b)) (bounded_inv (hR (qq b)))
    have u1 : flagWeightsSatisfy (S.affineLineGrading 1) (u : ℂ) := k2 ▸ natCast_has_bounded_annihilator (k1_2.trans ((val_prod_le_add ((eq_zero_of_zsmul_eq_zero hLowerBound36).trans (scale_le_level_bound R)) (val_prod_le_add (cs 0) (cs 0))).trans (S.intStep 0 2)))
    have hBlock : Condition (S.affineLineGrading 4) (Y b) := fun p q => hbStep (shifted_matrix_bounded p q) (segmentProfile c1 (shifted_matrix_bounded q p))
    exact ⟨level_step_bounded cs (up c1) (up u1) fun p q => up (hBlock p q), level_step_bounded cs (up c1) (up u1) fun p q => (congrArg _ (zero_sub _)).mp (hbStep hUnitPoint (hBlock p q))⟩
  clear hpq2
  obtain ⟨K, K', hBlockK, ⟨hKBlock, k1_2⟩, k2, hLower, hFirstTerm, hMulLe⟩ : ∃ K K' : weights5 s, (Condition (S.affineLineGrading (12 + 2 * #β)) K ∧ Condition (S.affineLineGrading (12 + 2 * #β)) K') ∧ (K * K' = 1 ∧ IsIntegralMatrix2 E K ∧ IsIntegralMatrix2 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → LieFrameReduction.IsPlaneNorm (mul_supported A ϖ s col I₁) K K' ∧ LieFrameReduction.IsPlaneNorm (mul_supported A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : weights5 s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have hFirstComponent := fun b m => (t.liftArgumentPerm b m).1
    clear y2 hGradingLe
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨bounded_one4, bounded_one4⟩, ⟨by simp, hEntriesOne, hEntriesOne, by simp⟩, by simp [LieFrameReduction.IsPlaneNorm], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hYCube hFirstComponent sY ⊢
      obtain ⟨G, G', hGPair, ⟨hStepAux5, g1, g2, hInnerComp⟩, hComp, hSizeBound, hGLe, hDoubleG⟩ := ih c0.2 scaled_C_zero_add_beta_le_C_zero_aux.2 cubic_constant_bound_le_n.2 hYCube.2
        (fun a m a' m' => hYCommute a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) sY.2 hFirstComponent.2 x1.2
      have cg : Commute (Y b) G := (hSizeBound _).1 fun a m => hYCommute b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u0, u1, huProp⟩ := primeToPTorsion_of_core_inputs c0.1 hYCube.1 hStepAux5 cg
      have i := levelStep_mul_neg_eq_one c0.1 hYCube.1 u
      have hCMem : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have hUMem : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have hTransformEntries : ∀ Y : weights5 s, IsIntegralMatrix2 E Y → IsIntegralMatrix2 E (levelStepCount (c b) u Y) := fun Y a p q => add_mem (hEntriesOne p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) hUMem) (add_mem (one_mem _) (mul_mem hCMem (pow_mem hUMem 2)))) (add_mem (a p q) (mul_mem hUMem (hEntriesMul a a p q))))
      have hYEntries : IsIntegralMatrix2 E (Y b) := fun p q => sub_mem (shift_entries_mem_field E p q) (mul_mem hCMem (shift_entries_mem_field E q p))
      have c1 : Commute G (levelStepCount (c b) u (Y b)) := conj_levelStep_of_semiconj u cg.symm
      have c2 : G' * levelStepCount (c b) u (-Y b) = levelStepCount (c b) u (-Y b) * G' := conj_levelStep_of_semiconj u (by
        rw [← mul_one (G' * _), ← hStepAux5, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 hStepAux5, one_mul])
      refine ⟨G * levelStepCount (c b) u (Y b), levelStepCount (c b) u (-Y b) * G', by
        rw [card_insert_of_notMem n]
        exact ⟨mul_bounded2 cs hGPair.1 fun p q => up ((sY.1 u u0).1 p q) le_self_add, mul_bounded2 cs (fun p q => up ((sY.1 u u0).2 p q) le_self_add) hGPair.2⟩,
        ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, hStepAux5], hEntriesMul g1 (hTransformEntries _ hYEntries),
        hEntriesMul (hTransformEntries _ fun p q => neg_mem (hYEntries p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := weightDiagonal_mul_shift_transpose (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) hEtaNe4
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hEtaNe4 i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, hInnerComp, ← mul_assoc,
          show (levelStepCount (c b) u (Y b))ᴴ = levelStepCount (c b) u (Y b)ᴴ by simp [levelStepCount], ← conj_levelStep_of_semiconj (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, shift_conjTranspose_eq_transpose, show (translationSum A ϖ s col b)ᵀᴴ = translationSum A ϖ s col b by rw [← shift_conjTranspose_eq_transpose, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := levelStep_preserves_submodule c0.1 (w.mulSupported_bracket_closed _ (shiftedX_mem_mulSupported (hFirstComponent.1.mono l))) (w.mulSupported_bracket_closed _ (w.shift_transpose_mem_span (hFirstComponent.1.mono l))) x1.1 cubic_constant_bound_le_n.1 scaled_C_zero_add_beta_le_C_zero_aux.1 u
        exact ⟨(hComp I₁ l).1.mul a.1, a.2.mul (hComp I₁ l).2⟩
      · rw [← mul_assoc, (hSizeBound T).1 a.2, mul_assoc, conj_levelStep_of_semiconj u a.1, mul_assoc]
      · rw [← mul_assoc, (hSizeBound T).2 a.2, mul_assoc, conj_levelStep_of_semiconj u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, hGLe Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (conj_levelStep_of_semiconj u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : levelStepCount (c b) u (Y b) * Z = Z := by simp [levelStepCount, add_mul, mul_assoc, huProp Z e]
        have := hDoubleG Z (by simpa only [c1.mul_pow, pow_succ (levelStepCount (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], huProp Z e, this.2⟩
  have hInvMulK := mul_eq_one_comm.1 hKBlock
  have hIntertwineKInv : ∀ i π, totalVariationDistance (Upper s (I' i) π) * K = K' * totalVariationDistance (Upper s (I' i) π) ∧ totalVariationDistance (Upper s (I' i) π) * K' = K * totalVariationDistance (Upper s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((hLower _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← hKBlock, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, hKBlock, mul_one]
    · have a := (t.liftArgumentPerm b m).2.2.1 i
      have a' : Odd (sumOutside (I' i) (-b)) := by simpa [sumOutside] using a
      simp only [Y, w.shiftedX_transpose, mul_sub, mul_smul_comm, parity_sign_mul_shift, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, totalVariationDistance U * totalVariationDistance V = totalVariationDistance V * totalVariationDistance U := fun _ _ => hInvol _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun p q => alg_bound_mono (hBlockK.1 p q) hGradingLe, fun p q => alg_bound_mono (hBlockK.2 p q) hGradingLe, fun I₁ l => ⟨⟨hKBlock, k1_2⟩, fun σ => ((hLower _).1 fun b m => ?_).symm, fun X m => ⟨(k2 I₁ l).1 X m, (k2 I₁ l).2 X m⟩⟩,
    fun C h => (hLower C).1 fun b m => h _ (sub_mem (shiftedX_mem_mulSupported (t.liftArgumentPerm b m).1) (Submodule.smul_mem _ _ (w.shift_transpose_mem_span (t.liftArgumentPerm b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : IntVector r, b ⬝ᵥ μ σ = 0 → Commute (translationSum A ϖ s col b) (degree4 fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((shift_commutator_weight _).trans (by rw [e, zero_smul]))
    have e := (t.liftArgumentPerm b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.shiftedX_transpose]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := hFirstTerm Z (pow_four_commute hKBlock (hIntertwineKInv 0 _) (hIntertwineKInv 1 _) (tt _ _) (signDiagonal_mul_self _) (signDiagonal_mul_self _) a0 a1)
    rw [mul_assoc K', (hLower Z).1 fun b m => (e b m).symm, ← mul_assoc K', hInvMulK, one_mul] at a1
    obtain ⟨r1, -, hPairCondition⟩ := entry_root_of_unit_weight m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ hPairCondition r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (eq_of_commute_diag_entry_ne_zero (smul_right_injective _ (sq b k) c1) n)
      have z := (t.liftArgumentPerm b k).2.1 _ ⟨σ, rfl⟩
      have hDiffAddBPos := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have hDiffSubBPos := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.exists_lattice_matrix_factorization, hPairCondition.1, (t.liftArgumentPerm b k).1.1] at hDiffAddBPos
      rw [w.exists_lattice_matrix_factorization, hPairCondition.1, (t.liftArgumentPerm b k).1.neg2.1, mulVec_neg, dotProduct_neg] at hDiffSubBPos
      rw [w.dotProduct_mulVec_symm5, ← w.dyadicScale] at hDiffAddBPos hDiffSubBPos ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => totalVariationDistance (Upper s (I' i) (π i)) * Z = -(Z * totalVariationDistance (Upper s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [totalVariationDistance, diagonal_mul, Matrix.neg_apply, mul_diagonal, mem_upper_iff2] at this
    rw [← sub_add_cancel q.1 p.1, complementSum_add] at this
    simp only [add_assoc, Int.even_add (m := sumOutside (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [card_upper_eq_card_even_filter] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = Upper s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = Upper s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, mem_upper_iff2]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨hAtZero3, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, mem_upper_iff2] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (Upper s (I' 0) (π 0))ᶜ ∧ #W = #(Upper s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← card_upper_eq_card_even_filter, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (Upper s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← hAtZero3, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (growthRate _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [blockProjectionMatrix, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have hAtZero3 : ∀ p ∉ V 0, (blockProjectionMatrix (V 0) *ᵥ x) p = 0 := fun p h => by simp [blockProjectionMatrix, mulVec_diagonal, h]
  generalize blockProjectionMatrix (V 0) *ᵥ x = x at a b n hAtZero3
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, blockProjectionMatrix, mulVec_diagonal, h] using congrFun a p
  obtain ⟨hStepAux5, g1⟩ := hMulLe (of fun p _ => x p) (pow_four_mul hKBlock (hIntertwineKInv 0 (π' 0)) (hIntertwineKInv 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, totalVariationDistance, h, hAtZero3]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, totalVariationDistance, h, f1]))
  rw [← hStepAux5, ← mul_assoc, hInvMulK, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (hAtZero3 p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, degree4, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

theorem energy (hG : DominatesIterates F G) : RetractionForLocalCharts G := by
  intro r A ϖ s col E η μ w hη _ R I' π n g hLowerBound36 basisLinearCombination nR ⟨⟨c, _, hcProp⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have hEtaNe4 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : selectCoordinateBlock A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (weight_eq_indicator_diff w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, sumOutside I' (m + (prefixIndicator g b - prefixIndicator g a)) = sumOutside I' m := fun m a b => complementSum_add.trans (add_eq_left.2 (sum_eq_zero
    fun j u => chainVec_diff_off_image j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => hcProp i) j v)))
  have o' : ∀ m k, sumOutside I' (m + prefixIndicator g k) = sumOutside I' m := fun m k => by simpa [chainVec_zero] using o m 0 k
  let U' : Finset s := {p | Even (sumOutside I' p.1 + π) ∧ #(selectCoordinateBlock A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (sumOutside I' p.1 + π) ∧ #(selectCoordinateBlock A ϖ g p) = 1 := by simp [U']
  have dotProduct_mulVec_symm5 : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (sumOutside I' m + π) ∧ selectCoordinateBlock A ϖ g m = {0}) ∧ selectCoordinateBlock A ϖ g p = {k} ∧ p.1 = m + prefixIndicator g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (singleton_block_translate w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (singleton_block_translate w c p.2 e 0).2⟩, e, by simp [chainVec_zero]⟩
  have pB : ∀ m ∈ s, Even (sumOutside I' m + π) → selectCoordinateBlock A ϖ g m = {0} → blockProjectionMatrix U' * mulSpec s g m = mulSpec s g m := fun m a b e => Matrix.ext fun p k => by
    rw [blockProjectionMatrix, diagonal_mul, mulSpec, of_apply]
    by_cases q : p.1 = m + prefixIndicator g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (standardProductBasis w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have hNonzeroSameBlock : ∀ C, fiberTranslationCentralizer (mul_supported A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → selectCoordinateBlock A ϖ g p = selectCoordinateBlock A ϖ g q := fun C k p q z =>
    selectBlock_congr fun i => (w.entries_of_commute_diagWeight (k _ (diagWeight_mem_span (w.isAlgebraicOverCoords_single (mem_image_of_mem g (mem_univ i))).2)) z).1
  have hCentralizer : fiberTranslationCentralizer (mul_supported A ϖ s col (univ.image g)) (blockProjectionMatrix U') := centralizer_of_commute_elementary w fun a b ne => (elementary_mul_diagonal fun p q e => by
    have := (shift_mem_iff2 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, selectCoordinateBlock_shift w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (standardProductBasis w c h₀ c₀ k).1⟩
  have hSubmatrixEq : ∀ x : weights5 s, x.submatrix u u = (mulSpec s g m₀)ᵀ * x * mulSpec s g m₀ := fun x => Matrix.ext fun a b =>
    ((mul_columnMatrix_apply w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (mul_columnMatrix_apply w c h₀ c₀ _ _ a))).symm
  refine ⟨U', (and_iff_right_of_imp fun k₀ => ⟨⟨fun p a => mem_upper_iff2.2 ((mU p).1 a).1, hCentralizer, fun C k => mul_diagonal_eq_diagonal_mul fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    mul_diagonal_eq_diagonal_mul fun p q z => ?_, k₀.imp fun _ => And.right⟩).2 ⟨LieFrameReduction.productCoeff A ϖ s g (of fun a b => .X (u a, u b)), fun p q => ?_, ?_⟩⟩
  · have a := fun j m => (w.entries_of_commute_diagWeight (k _ (diagWeight_mem_span (w.isAlgebraicOverCoords_single (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, selectBlock_congr fun i => a _ (hcProp i)]
    grind
  · refine (((w.scaleChain cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (blockProjectionMatrix U'))) inf_le_left fun Y a Z b => ⟨w.mulSupported_bracket_closed Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * blockProjectionMatrix U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← hCentralizer Y a, ← mul_assoc Z, show Z * blockProjectionMatrix U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (diagWeight_mem_span (w.isAlgebraicOverCoords_single (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [diagWeight_single2, blockProjectionMatrix, mU, e₀, c₀, s₀ _] at this
  · simp only [blockProjectionMatrix, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨k1_2, m, a1, a2, a3, hMulLeftLe⟩, l, m', b1, b2, hRightThird, hRightLast⟩ := And.intro (dotProduct_mulVec_symm5 p z.1.1.1) (dotProduct_mulVec_symm5 q z.2.1)
    have st : ∀ m ∈ s, selectCoordinateBlock A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [weight_eq_indicator_diff w c a, e]
    simp only [hMulLeftLe, hRightLast, add_dotProduct, singleton_injective (a3.symm.trans ((hNonzeroSameBlock C k p q z.1.2).trans hRightThird)),
      iso _ ⟨σ, rfl⟩ m a1 m' b1 a2.1 b2.1 (st m a1 a2.2) (st m' b1 b2.2)]
  · rw [LieFrameReduction.productCoeff, of_apply, minorDet3]
    split_ifs
    · exact det_generic_matrix_size_le (S := scaleOfGrowthBound hG.1 hLowerBound36) (((Fintype.card_prod _ _).trans (by rw [Fintype.card_coe])).trans_le ((val_prod_le_add basisLinearCombination basisLinearCombination).trans
        ((scaleOfGrowthBound hG.1 hLowerBound36).intStep 0 1))) (((Fintype.card_fin _).trans_le (card_le_univ _)).trans ((Fintype.card_fin _).trans_le
        (le_trans (show n + 1 ≤ scale2 R by nlinarith [square_le_bound R]) ((scaleOfGrowthBound hG.1 hLowerBound36).intStep 0 1)))) (fun a b => (u (orderEmbOfFin _ rfl a), u (orderEmbOfFin _ ‹_› b)))
        (fin hG hLowerBound36 4)
    all_goals exact ⟨by simp, by simp⟩
  intro G
  have hGSubmatrix : ∀ x, G x = LieFrameReduction.productCoeff A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, LieFrameReduction.productCoeff, map_apply, of_apply]
    split_ifs
    · refine (map_combinedGeneratorSystem2 (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [hGSubmatrix]
  refine ⟨by rw [hSubmatrixEq, Matrix.mul_one, firstMomentMatrix w c h₀ c₀, productCoeff_one2 w c], fun x x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hxLast => ?_⟩
  have hMulScale : ∀ m ∈ s, Even (sumOutside I' m + π) → selectCoordinateBlock A ϖ g m = {0} → x * mulSpec s g m = mulSpec s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, blockProjectionMatrix, diagonal_transpose] at t
    have := congrArg (· * mulSpec s g m₀) (scaled_C_zero_add_beta_le_C_zero_aux (mulSpec s g m * (mulSpec s g m₀)ᵀ) (centralizer_of_commute_elementary w fun a' b' ne => by
      rw [← Matrix.mul_assoc, RepSubgroupConjAndIndex w c a e ne, Matrix.mul_assoc, ← elementary_transpose, ← transpose_mul, RepSubgroupConjAndIndex w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (blockProjectionMatrix U'), pB m a b e, Matrix.mul_assoc (mulSpec s g m), blockProjectionMatrix, t] at this
    simpa only [hSubmatrixEq, Matrix.mul_assoc, firstMomentMatrix w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine hxLast _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← firstMomentMatrix w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := mulSpec s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, hMulScale _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (sumOutside I' p.1 + π) ∧ selectCoordinateBlock A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (sumOutside I' p.1 + π) ∧ #(selectCoordinateBlock A ϖ g p) = 1} := fun z => ⟨⟨_, (standardProductBasis w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (standardProductBasis w c z.2.1.2 z.2.2.2 z.1).2⟩
    have hSumEqIff : ∀ (a b : M) k l, a.1.1 + prefixIndicator g k = b.1.1 + prefixIndicator g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((standardProductBasis w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (standardProductBasis w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have hColumnEqOne : ∀ p q : s, ¬ (Even (sumOutside I' q.1 + π) ∧ #(selectCoordinateBlock A ϖ g q) = 1) → x p q = (1 : weights5 s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [blockProjectionMatrix, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (hColumnEqOne p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (sumOutside I' p.1 + π) ∧ #(selectCoordinateBlock A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (hColumnEqOne _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (hSumEqIff _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, hMulLeftLe⟩ := dotProduct_mulVec_symm5 _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext hMulLeftLe.symm)⟩⟩)] at cubic_constant_bound_le_n
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (hMulScale _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (mul_columnMatrix_apply w c b.2.1.2 b.2.2.2 x _ b.1)))).trans cubic_constant_bound_le_n
    simp [mul_apply, mulSpec, e, hSumEqIff, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, hpThird, hpLast⟩ := productLift_intertwining_props w c hEtaNe4 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, hpThird, fun y e => hpLast _ ?_⟩
  · rw [blockProjectionMatrix, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, hMulLeftLe⟩ := dotProduct_mulVec_symm5 q a
      rw [show q = ⟨_, (standardProductBasis w c a1 a2.2 k).1⟩ from Subtype.ext hMulLeftLe, ← mul_columnMatrix_apply w c a1 a2.2 x, ← mul_columnMatrix_apply w c a1 a2.2 (LieFrameReduction.productCoeff A ϖ s g _),
        p1 m a1 a2.2, hMulScale m a1 a2.1 a2.2]
    · simp
  have hB : (mulSpec s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + prefixIndicator g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      mulSpec s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, mulSpec, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, hSubmatrixEq yᵀ, Matrix.mul_assoc _ (mulSpec s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (mulSpec s g m₀),
    ← hMulScale _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    firstMomentMatrix w c h₀ c₀, Matrix.one_mul]
end PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2
