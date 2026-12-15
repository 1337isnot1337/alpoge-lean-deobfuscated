/- Reading edition
Shows the minor log defects are definable along embeddings, derives moment inequalities
among them, and proves any uniform box bound is at most the Wronskian step defect.
-/

import P.SurfaceInequalities.F.FrameTripleProductMinorBounds
import P.SurfaceInequalities.M.MatrixQuantitiesRatioDefinable
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities

open Module ValuedFunctionFields HasDefinableGraph HasBoundedFibers CyclicGraphData Coordinates4 Filter

variable {g s M N : ℕ}

theorem FrameEvaluationMatrices.logDefects_definable (interpTreeBounds : HasDefinableGraph.BoxEstimates) (hThreshold10 : ThresholdDefinability) {K : Type} [Field K] (z : FrameEvaluationMatrices K g s M) :
    IsLogRatioDefinable ⊤ (fun τ => (z.map τ.φ).hSecondRow τ.v) ∧ IsLogRatioDefinable ⊤ (fun τ => (z.map τ.φ).logGap τ.v) ∧
      IsLogRatioDefinable ⊤ fun τ => (z.map τ.φ).parameterExtension τ.v := by
  have al := interpTreeBounds.alg K ⊤
  have hMon := interpTreeBounds.mon K ⊤
  have tr := interpTreeBounds.trop K ⊤
  have hw (w) := (hThreshold10 K ⊤).1 s M w z.b z.ξ (fun _ => trivial) fun _ => trivial
  have hc {r : ℕ} (A A' : Matrix (Fin r) (Fin M) K) (x j) : IsRegularFamily2 ⊤ fun τ => columnReplacementDet (A.map τ.φ) (A'.map τ.φ) x j :=
    al.det _ _ (MatrixRulesProof.updateCol_algebraic _ _ _ (fun _ _ => al.atom _ trivial) fun _ => al.atom _ trivial)
  have hu {r : ℕ} (A : Matrix (Fin r) (Fin M) K) (w x) :
      IsRatioOfValuationSuprema ⊤ fun τ => inverseWeightedMinorNorm τ.v (A.map τ.φ) (wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ w) x :=
    hMon.inv _ (hMon.sup _ _ fun j => hMon.mul _ _ (hMon.atom _ (hc A A x j)) (hw w j))
  exact ⟨tr.neg _ (tr.log _ (interpTreeBounds.mat K _ ⊤ _ (fun τ => z.V₁.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 1)).1),
    tr.neg _ (tr.log _ (interpTreeBounds.mat K _ ⊤ _ (fun τ => z.V₂.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 2)).1),
    tr.max _ _ tr.zero (tr.neg _ (tr.log _ (hMon.sup _ _ fun a => hMon.mul _ _
      (interpTreeBounds.mat K _ ⊤ _ (fun τ => (z.map τ.φ).row.submatrix a id) _ (fun _ _ => al.mul _ _ (al.sub _ _
        (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _)) (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _))) (hc _ _ _ _)) (hw 32)).1
      (hMon.prod _ _ _ fun _ _ => hMon.mul _ _ (hMon.mul _ _ (hu _ _ _) (hu _ _ _)) (hu _ _ _)))))⟩

section Base

variable (k : GaloisBasis) (boxData2 : BranchNormAgreement) (interpTreeBounds : HasDefinableGraph.BoxEstimates) (sp : HasBoundedFibers.BoxEstimates) (re : LocalAlgebraProperties) (pointBounds5 : PointBounds2) (activeIndex : ApproximateDeterminantBound)
  {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω} (hB : FunctionFieldBase L t)
  {D : FrameEvaluationData Ω F g s M} (h : D.IsWellFormed N)
include k boxData2 interpTreeBounds sp re pointBounds5 activeIndex hB h

theorem mollified_log_penalty_le_delta (β : NormalizedPlace L t) : D.evaluationMatrices.parameterExtension (valuationToAbsoluteValue β.1) ≤ delta L D.X β.1 := by
  have hg : 2 ≤ genus2 Ω F := h.genus2 ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  refine max_le (Real.sInf_nonneg ?_) (le_of_forall_pos_le_add fun η hη => ?_)
  · rintro _ ⟨S, M', hm, -, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun γ hγ =>
      ((k.model.coord L Ω F t hB D.X β S M' hm.pre γ).2.2.2 hγ).1.le) zero_le_two
  have := hB.char
  have hu : valuationToAbsoluteValue β.1 (N.factorial : Ω) = 1 := by
    have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    rw [map_natCast] at this
    simp [mollify_apply, this]
  have hBound {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (f : Fin r → F) (hf : ∀ i, f i ∈ D.X.R w 0) (a : Fin r → Ω) :
      norm2 (valuationToAbsoluteValue β.1) (evaluationMatrix3 D.Q f) (wt (valuationToAbsoluteValue β.1) D.evaluationMatrices.b D.evaluationMatrices.ξ w) a = gaussSupNorm D.X w β.1 (∑ i, a i • f i) :=
    (((pointBounds5 Ω F D.X s D.b h.branch N w M D.Q r f h0 (h.vanishing_weights.mono h1) h.progressionPlaces hf).2.2 (valuationToAbsoluteValue β.1)).2 (mollify_isNonarchimedean _) hu a).symm.trans
      (boxData2 L Ω F t hB D.X β hg s D.b h.branch w h0 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)))
  obtain ⟨r, e, he, hon⟩ := (k.elimination4 L Ω F t hB hg C 32 (by omega)).1.1 β
  obtain rfl : r = dim g 32 := by
    rw [← HasOrthogonalBasis.finrank_eq_of_span_eq hon he, ← h.genus2, hC]
    exact (sp.dim Ω F D.X 32 hg).2.2 (by omega)
  obtain ⟨γ, h0, h1, h2⟩ := activeIndex L Ω F t hB hg C β _ e η hη he hon
  rw [WeightedCopyFamily.ν] at hon
  rw [hC] at he hon h1 h2
  have hmem (i) : e i ∈ D.X.R (32 : ℕ) 0 := he.le (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : weightedMaxMinor (valuationToAbsoluteValue β.1) (evaluationMatrix3 D.Q e) (wt (valuationToAbsoluteValue β.1) D.evaluationMatrices.b D.evaluationMatrices.ξ 32) = 1 := by
    refine ((interpTreeBounds.coeff_bounds Ω _ _ (valuationToAbsoluteValue β.1) _ _ (mollify_isNonarchimedean _) fun j =>
      (h.exists_wt_eq_abs_nonzero _ pointBounds5 (by omega) le_rfl j).imp fun _ h => h.2).2 fun a => ?_).1
    rw [hBound (by omega) le_rfl e hmem]
    exact (congrArg _ (hon a)).trans (by rw [Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]; rfl)
  have h4 := h.eval_volume_le_weighted_generator_sup (valuationToAbsoluteValue β.1) k.saturated_of_lift_base re pointBounds5 interpTreeBounds.augmentedJacobian4 (mollify_isNonarchimedean _) (fun i => ∑ j, γ i j • e j) fun i => by
    obtain ⟨n, c, q, h5, hRest⟩ := h2 i
    refine ⟨n, c, q, fun l => ⟨?_, (h5 l).2⟩, hRest⟩
    obtain ⟨_, ⟨a, ha, a', ha', rfl⟩, c, hc, e⟩ := (h5 l).1
    obtain ⟨a, rfl⟩ := exists_coeffs_of_mem h.p ha.1
    obtain ⟨a', rfl⟩ := exists_coeffs_of_mem h.p ha'.1
    obtain ⟨c, rfl⟩ := exists_coeffs_of_mem h.q hc.1
    exact ⟨a, a', c, (hBound (by omega) (by omega) _ (IsSectionBasis.mem_of_inputs h.p) a).trans_le ha.2,
      (hBound (by omega) (by omega) _ (IsSectionBasis.mem_of_inputs h.p) a').trans_le ha'.2,
      (hBound (by omega) (by omega) _ (IsSectionBasis.mem_of_inputs h.q) c).trans_le hc.2, e⟩
  rw [((pointBounds5 Ω F D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.vanishing_weights h.progressionPlaces hmem).2.1 _ γ).1,
    ((interpTreeBounds.augmentedJacobian4 Ω _ _ (evaluationMatrix3 D.Q e)).2 (valuationToAbsoluteValue β.1) _ fun j => (h.wt_pos _ pointBounds5 (by omega) le_rfl j).le).1, h3, mul_one] at h4
  exact (neg_le_neg (Real.log_le_log ((valuationToAbsoluteValue β.1).pos h0) h4)).trans h1

theorem weighted_first_moment_nonneg (no : DimensionFormula2) (hBranch13 : WeightedMinorFirstMomentFormula) (frameSlope : FrameSlopeInequality) (hs : IsAdmissiblePlaceFunction fun β : NormalizedPlace L t => D.evaluationMatrices.parameterExtension (valuationToAbsoluteValue β.1)) :
    0 ≤ (4 - 5 * g : ℤ) * mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.hSecondRow (valuationToAbsoluteValue β.1)) +
      (g : ℤ) * mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.logGap (valuationToAbsoluteValue β.1)) +
      (0 : ℤ) * mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.parameterExtension (valuationToAbsoluteValue β.1)) ∧
    0 ≤ (-(2 * g + 1) : ℤ) * mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.hSecondRow (valuationToAbsoluteValue β.1)) +
      (2 * g + 1 : ℤ) * mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.logGap (valuationToAbsoluteValue β.1)) +
      (1 - g : ℤ) * mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.parameterExtension (valuationToAbsoluteValue β.1)) := by
  have hg : 2 ≤ genus2 Ω F := h.genus2 ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  have hMean := k.degreeSub.mean L Ω t hB
  have neg (ψ : NormalizedPlace L t → ℝ) (hψ : IsAdmissiblePlaceFunction ψ) : mean2 (fun β => -ψ β) = -mean2 ψ :=
    show mean2 (-ψ) = _ by simpa using hMean.linear2.smul (-1) ψ hψ
  obtain ⟨n1, hN1, -⟩ := no L Ω F t hB hg C
  obtain ⟨m1, -, hRhoInv⟩ := k.extension10 L Ω F t hB hg C
  obtain ⟨v1, v2⟩ := hBranch13 L Ω F t hB hg C s N 1 M _ D.b D.Q D.f₁ (hC ▸ h.branch) one_pos (hC ▸ h.vanishing_weights.mono (by omega))
    (hC ▸ h.progressionPlaces) (hC ▸ h.one) n1 _ fun _ => rfl
  obtain ⟨hTransfer, hTransfer2⟩ := hBranch13 L Ω F t hB hg C s N 2 M _ D.b D.Q D.f₂ (hC ▸ h.branch) two_pos (hC ▸ h.vanishing_weights.mono (by omega))
    (hC ▸ h.progressionPlaces) (hC ▸ h.secondForm) (k.elimination4 L Ω F t hB hg C 2 le_rfl).1 _ fun _ => rfl
  have e1 : mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.hSecondRow (valuationToAbsoluteValue β.1)) = C.la := by
    have := neg _ v1
    rw [v2, neg_neg, Nat.cast_one, hN1, hC] at this
    exact this
  have e2 : mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.logGap (valuationToAbsoluteValue β.1)) = C.la + C.twelveLambdaSubMeanDelta := by
    have := neg _ hTransfer
    rw [hTransfer2, neg_neg, Nat.cast_ofNat, hRhoInv 2 le_rfl, hC] at this
    exact this.trans (by push_cast; ring)
  have hMomentLe : mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.parameterExtension (valuationToAbsoluteValue β.1)) ≤ C.meanDelta := by
    have s1 : IsAdmissiblePlaceFunction fun β : NormalizedPlace L t => -D.evaluationMatrices.parameterExtension (valuationToAbsoluteValue β.1) := hMean.map₂ (fun a _ => -a) _ _ (by simp) hs hs
    have := hMean.linear2.nonneg _ (hMean.map₂ (fun a b => a + b) _ _ (by simp) m1 s1) fun β => by
      have := mollified_log_penalty_le_delta k boxData2 interpTreeBounds sp re pointBounds5 activeIndex hB h β
      rw [← hC] at this
      exact sub_nonneg.mpr this
    have h2 := hMean.linear2.add _ _ m1 s1
    rw [neg _ hs] at h2
    exact sub_nonneg.mp (this.trans_eq h2)
  have x := frameSlope L Ω F t hB hg C
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast h.two
  have hk : C.meanDelta = 12 * C.la - C.twelveLambdaSubMeanDelta := by rw [WeightedCopyFamily.twelveLambdaSubMeanDelta]; ring
  simp only [h.genus2] at x
  rw [hk] at hMomentLe
  rw [e1, e2]
  push_cast
  exact ⟨by linarith, by nlinarith⟩

end Base

theorem box_bound_le_step_defect (cl : FunctionFieldInputs) (re : LocalAlgebraProperties) (pointBounds5 : PointBounds2) (jetIndex : WeightedMinorProperties) (hHeightBound65 : EvaluationSupFormula) (sp : HasBoundedFibers.BoxEstimates) (wronskian8 : WronskianCondition)
    {K : Type} [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] {D : FrameEvaluationData Qbar K g s M} (h : D.IsWellFormed N)
    (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) {y : ℝ} (hy : HasUniformBoxBound g v D.X D.b N y) : y ≤ D.evaluationMatrices.parameterExtension v := by
  have pt {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) {f : Fin r → K} (hf : IsSectionBasis D.X w f) (x : MinorRowIndex r M) : ∃ c,
      inverseWeightedMinorNorm v (evaluationMatrix3 D.Q f) (wt v D.evaluationMatrices.b D.evaluationMatrices.ξ w) x = v c ∧ ∑ i, (c • adjugateRow (evaluationMatrix3 D.Q f) x) i • f i ∈ D.X.R w 0 ∧
        HodgeIndexProperty.CoordinateFamily v D.X D.b N w (∑ i, (c • adjugateRow (evaluationMatrix3 D.Q f) x) i • f i) := by
    obtain ⟨c, c1, c2⟩ := exists_scaled_adjugate_bound v (evaluationMatrix3 D.Q f) (h.exists_wt_eq_abs_nonzero v pointBounds5 h0 h1) x
    refine ⟨c, c1, sum_smul_mem_frame_space hf _, fun Q hQ => ?_⟩
    by_cases hb : Q.val D.X.x ∈ Set.range D.b
    · obtain ⟨l, hl⟩ := hb
      have : ⨅ l, v (Q.val D.X.x - D.b l) = 0 := le_antisymm
        ((ciInf_le (Set.finite_range _).bddBelow l).trans (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      simp [this, h0.ne']
    · obtain ⟨j, rfl⟩ : Q ∈ Set.range D.Q := h.progressionPlaces ▸ ⟨hQ.1, hb, hQ.2⟩
      rw [(h.has_expansion_sum_and_deriv cl re hf _ j).1.2]
      exact c2 j
  choose c c1 c2 using pt (by omega) (by omega) h.p
  choose c' finiteness_branch_of_auxiliary_results hCoeffMem65 using pt (by omega) (by omega) h.q
  have h1 : D.evaluationMatrices.weightedGeneratorSup v ≤ (Real.exp y)⁻¹ := by
    refine Real.iSup_le (fun a => ?_) (by positivity)
    have h2 := hy (fun i => (_, _, _)) fun i => ⟨c2 (a i).1, c2 (a i).2.1, hCoeffMem65 (a i).2.2⟩
    have h3 : (evaluationMatrix3 D.Q fun i => D.wronskian7 (c (a i).1 • adjugateRow D.evaluationMatrices.B (a i).1) (c (a i).2.1 • adjugateRow D.evaluationMatrices.B (a i).2.1)
        (c' (a i).2.2 • adjugateRow D.evaluationMatrices.C (a i).2.2)) =
        Matrix.diagonal (fun i => c (a i).1 * c (a i).2.1 * c' (a i).2.2) * D.evaluationMatrices.row.submatrix a id := by
      ext i j
      rw [Matrix.diagonal_mul, evaluationMatrix3, Matrix.of_apply, FrameEvaluationData.wronskian_mul_smul]
      exact ((h.has_expansion_gen_row cl re (a i) j).smul cl _).2
    have h4 := hHeightBound65 Qbar K D.X s D.b h.branch N 32 M D.Q _ _ (by omega) h.vanishing_weights h.progressionPlaces (fun i => h.wronskian_mul_mem_frame_space re
      (c (a i).1 • adjugateRow D.evaluationMatrices.B (a i).1) (c (a i).2.1 • adjugateRow D.evaluationMatrices.B (a i).2.1) (c' (a i).2.2 • adjugateRow D.evaluationMatrices.C (a i).2.2)) v
    rw [h3] at h4
    replace h4 := h4.trans (((jetIndex Qbar _ _ _).2 v _ fun j => (h.wt_pos v pointBounds5 (by omega) le_rfl j).le).1 _)
    rw [← one_div, le_div_iff₀' (Real.exp_pos y)]
    refine le_of_eq_of_le (congrArg _ (Eq.trans ?_ h4.symm)) h2
    rw [Matrix.det_diagonal, map_prod, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, ← c1, ← c1, ← finiteness_branch_of_auxiliary_results]
    rfl
  have h5 := Real.log_le_log (h.weighted_generator_sup_pos v cl re pointBounds5 jetIndex sp wronskian8 hWitness) h1
  rw [Real.log_inv, Real.log_exp] at h5
  exact le_max_of_le_right (by linarith)

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities
