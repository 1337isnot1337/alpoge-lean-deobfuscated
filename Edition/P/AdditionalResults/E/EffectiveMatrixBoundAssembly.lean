/- Reading edition
Proves effective invariant projection, trace dual denominator and subalgebra projection
bounds by applying earlier results to ι × ι, then combines them into effective Lie
centralizer bounds.
-/

import P.AdditionalResults.E.ExplicitTracePairingExponentBounds
import P.AdditionalResults.T.ThetaDenominatorBoundStatements
import P.AdditionalResults.B.BoundedRationalSymplecticProjections
import P.AdditionalResults.B.BoundedProjectionsOntoMatrixAlgebras
import P.AdditionalResults.C.CentralizerAndTraceDenominatorBounds

set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem effective_invariant_projection_bound : EffectiveInvariantProjectionBound := by
  refine fun ι _ _ R₀ hR hκ => ⟨Fintype.card ι ^ 3 + 2, GrowthBounds.cross_layer_cons_zero hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), fun E J W X right_base_of_compatible_forms hE hIndexJ r st => ?_⟩
  clear hκ hR
  obtain ⟨P, p1, p2⟩ := exists_rational_orthogonal_projection right_base_of_compatible_forms r st
  obtain ⟨f1, f2⟩ := right_base_of_compatible_forms.transpose_mul_antisymm_posDef
  have fix : ∀ x ∈ W, realMatrix P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (right_base_of_compatible_forms.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, logDeriv2 E x y = x ⬝ᵥ realMatrix (queryKey E) *ᵥ y := fun x y => by
    rw [logDeriv2]
    congr 2
  have sk : (realMatrix (queryKey E))ᵀ = -realMatrix (queryKey E) := (congrArg (fun x => realMatrix (queryKey x)) right_base_of_compatible_forms.fiberPerm).trans (map_neg (ratMatrixToRealHom.comp intMatrixToRatHom) E)
  have sq : realMatrix (queryKey E) * realMatrix (queryKey E) = -1 := by
    rw [← ratMatrixToReal_mul, ← intMatrixToRat_mul, hE.1]
    exact (map_neg (ratMatrixToRealHom.comp intMatrixToRatHom) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |realMatrix (queryKey E) i j| ≤ 1 := fun i j => by
    simp only [realMatrix, queryKey, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * realMatrix P = realMatrix P * J ∧ ∀ i j, |realMatrix P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize realMatrix (queryKey E) = e at *
  generalize realMatrix P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have hMulLeftLe : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], hMulLeftLe, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have hTransposeComm : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← hMulLeftLe, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [hTransposeComm, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, hTransposeComm, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := abs_mul_entry_le7 (abs_mul_entry_le7 hIndexJ b) (abs_entry_le_of_posSemidef s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (abs_mul_entry_le7 b hIndexJ l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, right_base_of_compatible_forms.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have hBoundNonneg8 := (abs_nonneg _).trans (hIndexJ i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nat_le_pow_of_two_le (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

theorem effective_trace_dual_denominator_bound (P : EffectivePairingDenominatorBound) (thetaTensorPowerProperties_holds : ThetaTensorPowerProperties) : EffectiveTraceDualDenominatorBound := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, b1, P⟩ := P (ι × ι) _ (hR.E 1) (GrowthBounds.card_self_prod_le_E_one hR hκ)
  rw [GrowthBounds.E_comp] at b1
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, GrowthBounds.exists_power_series_correction (k := 3) hR (by have := GrowthBounds.up (k := 3) b1; have := GrowthBounds.le_E_of_le 3 hκ; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), ?_⟩
  clear b1 hκ hR
  intro E J θ k _ η X C 𝒪 N' T D hE hBoundNonneg8 hIndexJ env hPos13 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hDNonneg10 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, hLeast3⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => flattenMatrix (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (thetaTensorPowerProperties_holds ι E J θ).2.2.2.1 T
    have ne : flattenMatrix (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (flattenMatrix (2 • 1)) W T' ((thetaTensorPowerProperties_holds ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨flattenMatrix a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N hPos13 => by
        obtain ⟨u, hUMem10, hu⟩ := G σ hσ N hPos13
        refine ⟨_, (thetaTensorPowerProperties_holds ι E J θ).2.2.2.2.2 N σ u hUMem10, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((blockDiagonal_mulVec_flatten u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * queryKey E * queryKey a).trace = z) →
        Dual (rowSchedule E) (𝒪.map φ) (flattenMatrix (realMatrix w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = flattenMatrix (2 • a) from rfl, cast_flatten_intMatrix, block_pairing_eq_rat_trace thetaTensorPowerProperties_holds, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.right_base_of_compatible_forms.pos (augmentedCoords (flattenMatrix (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((flattenMatrix (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := block_quadratic_double_one_le thetaTensorPowerProperties_holds hE hIndexJ
      have hBound2 := nat_le_pow_of_two_le p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize normSq2 (rowSchedule E) (rowSchedule J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hBound2 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 hBoundNonneg8, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) hDNonneg10, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((hLeast3 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((hLeast3 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [block_pairing_eq_rat_trace thetaTensorPowerProperties_holds] at hz
      exact ⟨z, by exact_mod_cast hz⟩

theorem effective_subalgebra_projection_bound (thetaTensorPowerProperties_holds : ThetaTensorPowerProperties) (r1 : hSizeBound8) : EffectiveSubalgebraProjectionBound := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, b1, e1⟩ := effective_invariant_projection_bound (ι × ι) _ (hR.E 1) (GrowthBounds.card_self_prod_le_E_one hR hκ)
  rw [GrowthBounds.E_comp] at b1
  refine ⟨c, GrowthBounds.up b1, fun E J X C right_base_of_compatible_forms hE hBoundNonneg8 hIndexJ env => ?_⟩
  obtain ⟨W, ⟨⟨hWProp, hWSpec, -⟩, -⟩, hLeast3⟩ := env.least
  obtain ⟨P, p1, p2, hPSpec, hPBound, hPProp⟩ := e1 _ _ W X ((thetaTensorPowerProperties_holds ι E J 0).2.1 right_base_of_compatible_forms) ((thetaTensorPowerProperties_holds ι E J 0).2.2.1 hE) (fun p q => by
    rw [rowSchedule, blockDiagonal_apply]
    split_ifs
    exacts [hIndexJ _ _, abs_zero.trans_le hBoundNonneg8]) hWProp hWSpec
  obtain ⟨e, Q, e0, hQ⟩ := exists_integral_matrix_multiple P
  have fix : ∀ x ∈ C, flattenedMulVecMap P x = x := fun x hx => ratMatrixToReal_injective (Matrix.ext fun i j =>
    congrFun ((flatten_real_matrix_action P x).trans (p2 _ ((hLeast3 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • flattenedMulVecMap P (queryKey z) = queryKey (flattenedMulVecMap Q z) := fun z => by rw [intMatrixToRat_matrix_action, ← hQ, smul_matrix_action]
  refine ⟨flattenedMulVecMap P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((hLeast3 _).1 (flatten_real_matrix_action P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := hPSpec (flattenMatrix (realMatrix x)) (flattenMatrix (realMatrix y))
    rw [← flatten_real_matrix_action, ← flatten_real_matrix_action, block_pairing_eq_rat_trace thetaTensorPowerProperties_holds, block_pairing_eq_rat_trace thetaTensorPowerProperties_holds] at this
    exact_mod_cast this
  · convert hPProp (a, b) (i, j)
    simp [flattenedMulVecMap, flattenMatrix, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : rowSchedule J * realMatrix (queryKey Q) = realMatrix (queryKey Q) * rowSchedule J := by
      have : realMatrix (queryKey Q) = (e : ℝ) • realMatrix P := by
        rw [← hQ]
        ext p q
        simp [realMatrix]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show rowSchedule J * realMatrix P = _ from hPBound]
    have hOne : flattenedMulVecMap Q 1 = (e : ℤ) • 1 := intMatrixToRat_injective (by rw [← int, intMatrixToRat_zsmul, intMatrixToRat_one, fix 1 C.one_mem, Int.cast_natCast])
    have hDvd : ∀ i j, (e : ℤ) * N ∣ (flattenedMulVecMap Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * shiftedVertexProduct Q j l) i l := by
        rw [show (e : ℤ) • u = u * flattenedMulVecMap Q 1 by rw [hOne, Matrix.mul_smul, mul_one], mul_apply]
        simp only [matrix_action_eq_sum_blocks, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, matrix_action_eq_sum_blocks, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (shiftedVertexProduct Q j l) (commute_block_of_blockDiagonal c1 j l) i l)
    choose m hm using hDvd
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← intMatrixToRat_zsmul]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

theorem effective_lie_centralizer_bounds (c0 : ArithmeticComputability) (hOneLeZ2 : EffectiveTraceOrthogonalBounds) (dvd_of_hat_eq_zero : EffectiveMatrixSubspaceBounds) (hExplicitTower : GrowthBounds.TracePairingDivisibilityBound) (e2 : EuclideanPlane) (e3 : EffectiveTraceDualDenominatorBound) (hEstimate12 : EffectiveSubalgebraProjectionBound) : EffectiveLieCentralizerBounds := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨a1, ha1Spec, hOneLeZ2⟩ := hOneLeZ2 ι R₀ hR hκ
  obtain ⟨a2, ha2Spec, dvd_of_hat_eq_zero⟩ := dvd_of_hat_eq_zero ι R₀ hR hκ
  obtain ⟨c, hcSpec, hExplicitTower⟩ := hExplicitTower ι R₀ hR hκ
  obtain ⟨a3, ha3Spec, e3⟩ := e3 ι R₀ hR hκ
  obtain ⟨hMulLeftLe, hFinal, hEstimate12⟩ := hEstimate12 ι R₀ hR hκ
  refine ⟨(a3 + hMulLeftLe + 2) * a2 + (c.factorial + (a3 + (a3 + hMulLeftLe + 2) * a1)) * c, GrowthBounds.exists_power_series_correction (k := 4) hR (by have := GrowthBounds.up (k := 4) hcSpec; have := GrowthBounds.up (k := 4) ha1Spec; have := GrowthBounds.up (k := 4) ha2Spec; have := GrowthBounds.up (k := 4) hFinal; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), ?_⟩
  clear hcSpec ha1Spec ha2Spec ha3Spec hFinal hκ hR
  intro E J θ k _ η X 𝔫 q T D hE hBoundNonneg8 hIndexJ pf mt down G
  obtain ⟨C, env⟩ := e2 ι E J T.right_base_of_compatible_forms
  obtain ⟨pr, e, e0, m1, hm1Spec, hProjSpec, hBound, hProjAux, hProjLast⟩ := hEstimate12 E J X C T.right_base_of_compatible_forms hE hBoundNonneg8 hIndexJ env
  have q0 := down.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    normalizesModN (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ commutesModWithEndos J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := e3 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE hBoundNonneg8 hIndexJ env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N hPos13 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, hUMem10, u1, huSpec⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.right_base_of_compatible_forms.wittVariables hUMem10).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N hPos13).1 _ p hUMem10, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (hWitness | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 hWitness
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => nearIntertwine_trans (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := huSpec y hy
        exact ⟨z, hz, nearIntertwine_trans h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear e3 hEstimate12 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • queryKey l))ᵀ * queryKey E * queryKey a).trace = z := fun l r reindexRat hl => integral_trace_on_add_closure fun a ha => by
    have hrZeroCond : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos reindexRat q0).ne'
    have hrDvdQ : (r : ℤ) ∣ q := by exact_mod_cast reindexRat
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (queryKey a) = queryKey b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := hProjLast _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((hrDvdQ.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := hProjAux m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, intMatrixToRat_zsmul, intMatrixToRat_zsmul, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact hrDvdQ.mul_right _
    refine ⟨z, ?_⟩
    rw [hProjSpec, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (queryKey l)ᵀ = queryKey lᵀ from rfl,
      ← intMatrixToRat_mul, ← intMatrixToRat_mul, trace_intMatrixToRat, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (queryKey x * pr (queryKey y)).trace = r * z := fun x r reindexRat hx y => by
    have hrZeroCond : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos reindexRat q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r reindexRat fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [hProjSpec, hm1Spec _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (queryKey (-(x * E))ᵀ)ᵀ = queryKey (-(x * E))ᵀᵀ from rfl, ← intMatrixToRat_mul, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hDNonneg10 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have hXLe : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 hXLe hδ ⊢
  have hProjBound := small_of_bounded_integral_projection (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + hMulLeftLe)) δ0 m1 hm1Spec (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((hBound i j a b).trans (pow_le_pow_left₀ (by linarith) hXLe _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [intMatrixToRat_single_one, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have hPowAddLe : ∀ n, (p ^ (a3 + hMulLeftLe) + 2) ^ n ≤ p ^ ((a3 + hMulLeftLe + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + hMulLeftLe) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, hNSpec, hN⟩ := (hOneLeZ2 _ _ (by positivity) hProjBound).2 env.nd
  have hPos13 := hNSpec.1
  refine ⟨(dvd_of_hat_eq_zero _ (by positivity)).1 _ _ ((hPowAddLe a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, trace_projection_of_divisibility (U := 𝔫.toSubmodule) down (by positivity)
      (hExplicitTower 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r reindexRat x hx h i j => ?_), ?_⟩
  · rw [env.lieCenter]
    exact ((dvd_of_hat_eq_zero _ (by positivity)).2.2 _ ⊥ hProjBound fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := hNSpec.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r reindexRat h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, intMatrixToRat_single_one, trace_single_mul, sub_eq_zero] at this
    rw [hm1Spec _ hB, trace_mul_comm, ← this] at hz
    simp only [queryKey, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nat_le_pow_of_two_le p2 _) (mul_le_mul hδ (hN.trans (hPowAddLe a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end ThetaMatrixArithmetic
