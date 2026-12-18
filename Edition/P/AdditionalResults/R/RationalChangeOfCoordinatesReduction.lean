/- Reading edition
Shows that an invertible linear change of coordinates preserving rational points
transports admissible setups. Combined with a determinant input, this reduces a
matrix-bounded setup to one with bounded heights in the identity frame.
-/

import P.AdditionalResults.L.LinearMapHeightComparisons
import P.AdditionalResults.A.AdaptedPolynomialsAndBlockEvaluationPoints
import P.AdditionalResults.L.LinearConjugacyOfReductionData
set_option autoImplicit false

namespace ValuationHeights3.G
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences DerivationHeights.ProjPolynomial Matrix
open DerivationHeights.Compatibility (linearCombination6 homogeneous_linear_combination eval_linearCombination_X)
attribute [local irreducible] slotDegree
variable {M κ δ k G : ℕ} {D : depth4 M κ δ}
def firstRadius (x : ProjCoords M) : Prop := ∀ j, ∃ q : ℚ, x j = q

theorem ratio_scalar_descends (ok : D.withinBounds k G) (hMax2 : D.SubmodulesInCoordinateSpan) {a b : Fin (M + 1) → FinSuccPolynomial M Qbar} (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (selectedCoordinates : ∀ j, bind₁ b (a j) = X j) (hDistLe6 : ∀ j, bind₁ a (b j) = X j) (hZero5 : ∀ x, firstRadius x → firstRadius (weightedCopies a x)) (channelSide : ∀ x, firstRadius x → firstRadius (weightedCopies b x)) :
    ∃ D' : depth4 M κ δ, D'.withinBounds k G ∧ D'.SubmodulesInCoordinateSpan ∧ ∀ y ∈ D'.P 1, weightedCopies a y ∈ D.P 1 := by
  obtain ⟨F, hF⟩ : ∃ F : Fin (M + 1) → FinSuccPolynomial M Qbar, ∀ j, F j = bind₁ a (bind₁ D.F (b j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = D.I.comap (bind₁ b) := ⟨_, rfl⟩
  have hMemIff : ∀ P, P ∈ I ↔ bind₁ b P ∈ D.I := fun P => by rw [hI, Ideal.mem_comap]
  have hEvalComm : ∀ (L : Type) [Field L] [Algebra Qbar L] (y : Fin (M + 1) → L), weightedCopies a (map_mem2 F y) = map_mem2 D.F (weightedCopies a y) := fun L _ _ y => by
    rw [show map_mem2 F y = weightedCopies b (map_mem2 D.F (weightedCopies a y)) from funext fun j => by
      rw [map_mem2, hF, ← aeval_weightedCopies, ← aeval_weightedCopies]; rfl, eval_comp_eq_self_of_bind_eq_X selectedCoordinates]
  have hZeroIff : ∀ y : ProjCoords M, I ≤ defectIdeal Qbar y ↔ D.I ≤ defectIdeal Qbar (weightedCopies a y) := fun y => ⟨fun h P p => (aeval_weightedCopies a y P).trans (h ((hMemIff _).2 (by
    rwa [bind_bind_eq_self_of_bind_eq_X selectedCoordinates]))), fun h P p => (congrArg (aeval · P) (eval_comp_eq_self_of_bind_eq_X hDistLe6 y)).symm.trans ((aeval_weightedCopies b _ P).trans (h ((hMemIff P).1 p)))⟩
  have e0 : ∀ y : ProjCoords M, weightedCopies a y = 0 → y = 0 := fun y h => by rw [← eval_comp_eq_self_of_bind_eq_X hDistLe6 y, h, weighted_copies_zero hb]
  have := D.prime
  let D' : depth4 M κ δ := ⟨D.two, D.pos, I, hI ▸ Ideal.IsPrime.comap _, fun P p m => by
      rw [hMemIff, ← homogeneous_component_bind_linear hb]; exact D.hom _ ((hMemIff P).1 p) m,
    ((Ideal.quotientEquivAlgOfEq Qbar (Ideal.ext fun P => (hMemIff P).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ Qbar D.I).comp (bind₁ b))
        ((Ideal.Quotient.mkₐ_surjective Qbar D.I).comp fun P => ⟨_, bind_bind_eq_self_of_bind_eq_X selectedCoordinates P⟩))).trdeg_eq.trans D.dim,
    F, fun j => by
      have := (hb j).aeval D.F D.mapFilt
      rw [mul_one] at this
      rw [hF]
      exact homogeneous_bind_linear ha this, fun P p => by
      rw [hMemIff, bind₁_bind₁, show (fun j => bind₁ b (F j)) = fun j => bind₁ D.F (b j) from funext fun j => by rw [hF, bind_bind_eq_self_of_bind_eq_X selectedCoordinates],
        ← bind₁_bind₁]
      exact D.maps _ ((hMemIff P).1 p),
    fun y h z => e0 y (D.nd _ ((hZeroIff y).1 h) (by rw [← hEvalComm, z, weighted_copies_zero ha]))⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v : ProjCoords M, algebraicTupleLogHeight (weightedCopies a v) ≤ algebraicTupleLogHeight v + C := affine_height_linear_forms_le_add_const a ha
  obtain ⟨C', hC'⟩ : ∃ C : ℝ, ∀ v : ProjCoords M, algebraicTupleLogHeight (weightedCopies b v) ≤ algebraicTupleLogHeight v + C := affine_height_linear_forms_le_add_const b hb
  have hPMemIff : ∀ l y, y ∈ D'.P l ↔ weightedCopies a y ∈ D.P l := fun l y => ⟨fun h => ⟨mt (e0 y) h.1, (hZeroIff y).1 h.2.1, hZero5 y h.2.2.1,
      h.2.2.2.map (Z := fun v w => weightedCopies a v = w) (C := C) (fun v w e => (hEvalComm _ v).trans (congrArg _ e)) (fun v w e => by rw [← e]; exact hC v) rfl⟩,
    fun h => ⟨fun z => h.1 (by rw [z, weighted_copies_zero ha]), (hZeroIff y).2 h.2.1, (congrArg firstRadius (eval_comp_eq_self_of_bind_eq_X hDistLe6 y)).mp (channelSide _ h.2.2.1),
      h.2.2.2.map (Z := fun w v => weightedCopies a v = w) (C := C') (fun w v e => (hEvalComm _ v).trans (congrArg _ e))
        (fun w v e => by rw [← eval_comp_eq_self_of_bind_eq_X hDistLe6 v, e]; exact hC' w) rfl⟩⟩
  refine ⟨D', ⟨ok.le, fun y h => (hZeroIff y).2 (ok.cut _ fun P p d => ?_), fun y h => (ok.diagonal_equalizer_stable _ ((hPMemIff _ y).1 h)).imp fun c u => (hPMemIff _ _).2 (by
      rwa [weightedCopies_smul ha, pow_one, show D'.F = F from rfl, hEvalComm]), fun H ⟨u, e, l, v⟩ => ?_⟩, ⟨fun P p l => ?_, fun L _ _ x φ V e t hφ v w => ?_⟩,
    fun y => (hPMemIff 1 y).1⟩
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m u => (aeval_weightedCopies a y _).trans (h _ ((hMemIff _).2 (by rw [bind_bind_eq_self_of_bind_eq_X selectedCoordinates]; exact D.hom P p m))
      ((homogeneous_bind_linear ha (homogeneousComponent_isHomogeneous m P)).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 u).trans d)))
  · obtain ⟨x, p, q⟩ := ok.dense (bind₁ b H) ⟨mt (hMemIff H).2 u, e, l, homogeneous_bind_linear hb v⟩
    exact ⟨weightedCopies b x, (hPMemIff _ _).2 (by rwa [eval_comp_eq_self_of_bind_eq_X selectedCoordinates]), (aeval_weightedCopies b x H).trans_ne q⟩
  · rw [← bind_bind_eq_self_of_bind_eq_X hDistLe6 P, hMax2.1 _ ((hMemIff P).1 p) (homogeneous_bind_linear hb l), map_zero]
  have s : ∀ j, x j ∈ Submodule.span Qbar (Set.range (weightedCopies a x)) := fun j => congrFun (eval_comp_eq_self_of_bind_eq_X hDistLe6 x) j ▸ aeval_linear_mem_coord_span (hb j) (weightedCopies a x)
  refine (hMax2.2 L (weightedCopies a x) φ V (Ideal.ext fun P => (Eq.congr_left (aeval_weightedCopies a x P)).trans ((Ideal.ext_iff.1 e _).trans ((hMemIff _).trans (by
      rw [bind_bind_eq_self_of_bind_eq_X selectedCoordinates])))) (eq_top_iff.2 (t.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun j =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (IntermediateField.adjoin Qbar (Set.range (weightedCopies a x))).toSubalgebra)).2
      (IntermediateField.subset_adjoin _ _) (s j))))) ?_ (fun c u O o => (v c u O o).trans (Finset.sup_le fun j _ => valuation_le_maxValuation_of_mem_span o (s j))) w).trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => aeval_linear_mem_coord_span (ha j) x))
  rw [← hEvalComm, ← show φ ∘ x = map_mem2 F x from hφ]
  exact funext fun j => by rw [Function.comp_apply, weightedCopies, comp_aeval_apply]; rfl

theorem embed2 (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ) (x : ProjCoords M) (h : firstRadius x) : firstRadius (A.map (algebraMap ℚ Qbar) *ᵥ x) := fun j => by
  choose q hq using h
  exact ⟨(A *ᵥ q) j, by rw [show x = algebraMap ℚ Qbar ∘ q from funext hq, ← RingHom.map_mulVec]; rfl⟩

theorem segre_closed_of_polynomial_maps (det : ImportedArithmeticInput) : boundedHeightCoordinateReduction := fun M κ δ D k G ok g U hMax2 hCoordMap regularOfDiff placeExtension low => by
  have := ok.le
  have := D.two
  have li : ∀ c : Fin (M + 1) → Qbar, ∑ l, C (c l) * X l ∈ D.I → c = 0 := fun c h => funext fun i => by
    simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) (hMax2.1 _ h (.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _))
  obtain ⟨y, hyMem, y2⟩ := CompatibleReduction.exists_eval_det_ne_zero (isHomogeneous_X Qbar) li ok.dense (g := 0) (H := 1) ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, le_rfl,
    isHomogeneous_one _ _⟩ (by omega)
  simp only [eval_X] at y2
  obtain ⟨B, hB⟩ : ∃ B, B = (of y)ᵀ.adjugate := ⟨_, rfl⟩
  have hBDetNe : B.det ≠ 0 := by rw [hB, det_adjugate, det_transpose]; exact pow_ne_zero _ y2
  obtain ⟨z, traceBounds, topGram⟩ := ok.dense _ (CompatibleReduction.isAdapted_mono (CompatibleReduction.isAdapted_prod (g := 1) (H := fun i => ∑ l, C (B i l) * X l) fun i =>
    ⟨fun q => hBDetNe (det_eq_zero_of_row_eq_zero i (congrFun (li _ q))), 1, le_rfl, .sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _⟩)
      (by rw [Fintype.card_fin]; omega))
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at topGram
  replace topGram : ∀ i, (B *ᵥ z) i ≠ 0 := topGram
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℚ, A.map (algebraMap ℚ Qbar) = diagonal (fun i => ((B *ᵥ z) i)⁻¹) * B := by
    choose q hq using fun i => (hyMem i).1.2.2.1
    have e : B = (of q)ᵀ.adjugate.map (algebraMap ℚ Qbar) := by
      rw [hB, show (of y)ᵀ = (algebraMap ℚ Qbar).mapMatrix (of q)ᵀ from Matrix.ext fun i j => hq j i, ← RingHom.map_adjugate]; rfl
    choose r hr using embed2 (of q)ᵀ.adjugate z traceBounds.2.2.1
    exact ⟨of fun i j => (r i)⁻¹ * (of q)ᵀ.adjugate i j, Matrix.ext fun i j => by rw [diagonal_mul, e, hr]; simp⟩
  have hADetUnit : IsUnit A.det := Ne.isUnit ((map_ne_zero (algebraMap ℚ Qbar)).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (topGram i)) hBDetNe))
  have ev : ∀ (N : Matrix (Fin (M + 1)) _ Qbar) (x : ProjCoords M), weightedCopies (fun i => linearCombination6 (N i) X) x = N *ᵥ x := fun N x => funext fun i => eval_linearCombination_X _ _
  have hInvBind : ∀ N N' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ, N * N' = 1 → ∀ j, bind₁ (fun i => linearCombination6 (N'.map (algebraMap ℚ Qbar) i) X)
      (linearCombination6 (N.map (algebraMap ℚ Qbar) j) X) = X j := fun N N' e j => MvPolynomial.funext fun x => by
    rw [IntegralChangeOfBasis.eval_bind4, eval_linearCombination_X, eval_X, show IntegralChangeOfBasis.weightedCopies (fun i => linearCombination6 (N'.map (algebraMap ℚ Qbar) i) X) x = N'.map (algebraMap ℚ Qbar) *ᵥ x from
      funext fun i => eval_linearCombination_X _ _]
    exact (congrFun (mulVec_mulVec x _ _) j).trans (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
  obtain ⟨D', o, m, p⟩ := ratio_scalar_descends ok hMax2 (fun j => homogeneous_linear_combination _ (isHomogeneous_X Qbar)) (fun j => homogeneous_linear_combination _ (isHomogeneous_X Qbar))
    (hInvBind _ _ (nonsing_inv_mul A hADetUnit)) (hInvBind _ _ (mul_nonsing_inv A hADetUnit)) (fun x h => by rw [ev]; exact embed2 _ x h) fun x h => by rw [ev]; exact embed2 _ x h
  refine ⟨D', o, m, fun v h => ?_⟩
  obtain ⟨x, hx, e⟩ : ∃ x ∈ D.P 1, ∀ i, v i = ((B *ᵥ z) i)⁻¹ * (B *ᵥ x) i := ⟨_, p v h, fun i => by
    refine Eq.trans ?_ (mulVec_diagonal (fun i => ((B *ᵥ z) i)⁻¹) _ i)
    rw [mulVec_mulVec, ← hA, ev, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv A hADetUnit,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]⟩
  obtain ⟨j, v0⟩ := Function.ne_iff.1 h.1
  replace v0 : v j ≠ 0 := v0
  have hZeroLe := zero_le_one.trans placeExtension
  have hCramer : ∀ w i, (of fun l => if l = i then w else y l).det = (B *ᵥ w) i := fun w i => by
    rw [hB, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
    exact congrArg Matrix.det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [updateRow_apply, e])
  have c : ((M + 1) * (2 * (M + 1) * (1 + (M + 1))) : ℕ) ≤ T 4 k := boostedConfig 3 0 ((Le.pairSub (le_tower3 0)).mul
    ((Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (le_tower3 0))).mul (Le.pairSub (le_tower3 0))))
  rw [one_mulVec, ← affineHeight_smul3 v (inv_ne_zero v0)]
  refine ((affine_height_comp_le (Fin.cons 1 ((v j)⁻¹ • v) : Fin (M + 2) → Qbar) Fin.succ).trans ((CompatibleReduction.hNz2 _).trans (Finset.sum_le_card_nsmul _ _
    (2 * (M + 1 : ℕ) * (U + (1 : ℕ) * (M + 1 : ℕ))) fun i _ => ?_))).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by linarith)))
  swap
  · rw [Finset.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 placeExtension) (show (0 : ℝ) ≤ (M + 1) * (M + 1) * (M + 1) by positivity)]
  by_cases i0 : v i = 0
  · refine le_trans ?_ (show (0 : ℝ) ≤ _ by positivity)
    have := affineHeight_pow ![1, (0 : Qbar)] 2
    rw [show (fun i => ![1, (0 : Qbar)] i ^ 2) = ![1, 0] from funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)] at this
    rw [Pi.smul_apply, i0, smul_zero]
    push_cast at this
    linarith
  have x0 : ∀ i, v i ≠ 0 → (B *ᵥ x) i ≠ 0 := fun i a => right_ne_zero_of_mul ((e i).symm.trans_ne a)
  let ν : Fin 2 × Fin (M + 1) → ProjCoords M := fun u => if u = (0, j) then x else if u = (1, i) then z else y u.2
  have n : ∀ k, ν (0, k) = (if k = j then x else y k) ∧ ν (1, k) = (if k = i then z else y k) ∧
      ν (Equiv.swap (0, j) (1, i) (0, k)) = (if k = j then z else y k) ∧ ν (Equiv.swap (0, j) (1, i) (1, k)) = if k = i then x else y k :=
    fun k => ⟨by simp [ν], by simp [ν], by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have t := det _ 1 (g.submatrix (Equiv.funUnique _ _) (Equiv.funUnique _ _)) (fun _ => ν) (fun _ => Equiv.swap (0, j) (1, i)) U
    (by rwa [det_submatrix_equiv_self]) (fun l => by
      simp only [Fin.forall_fin_two, n, hCramer]
      exact ⟨⟨x0 j v0, topGram j⟩, topGram i, x0 i i0⟩) (by linarith) fun u => by
      rw [submatrix_mulVec_equiv]
      refine (affine_height_comp_le _ _).trans (le_trans (le_of_eq ?_) (low (ν (u 0)) ?_))
      · exact congrArg (fun w => algebraicTupleLogHeight (g *ᵥ w)) (funext fun l => Fin.prod_univ_one _)
      · simp only [ν]
        split_ifs
        exacts [hx, D.lower_left_trace_eq_zero (by omega) traceBounds, D.lower_left_trace_eq_zero (by omega) (hyMem _).1]
  simp only [Fin.prod_univ_two, n, hCramer, Fin.sum_univ_one] at t
  refine le_trans (le_of_eq ?_) t
  rw [← affineHeight_smul3 _ (mul_ne_zero (x0 j v0) (topGram i))]
  refine congrArg algebraicTupleLogHeight (funext (Fin.forall_fin_two.2 ⟨mul_one _, ?_⟩))
  show (B *ᵥ x) j * (B *ᵥ z) i * ((v j)⁻¹ * v i) = (B *ᵥ z) j * (B *ᵥ x) i
  rw [e i, e j, mul_inv, inv_inv, mul_mul_mul_comm, mul_left_comm ((B *ᵥ x) j), mul_inv_cancel₀ (x0 j v0), mul_one,
    mul_inv_cancel_left₀ (topGram i)]

end ValuationHeights3.G
