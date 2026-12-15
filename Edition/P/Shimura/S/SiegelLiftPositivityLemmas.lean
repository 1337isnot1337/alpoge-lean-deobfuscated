/- Reading edition
Proves positivity of traces against positive definite forms, triviality of central
infinitesimally symplectic matrices, and block reindexing identities, and defines when a
real vector lifts a Siegel upper half-space point.
-/

import P.Shimura.R.RepresentationBlockDecomposition
import P.Shimura.G.GradedAutomorphismsOfHermitianDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.FinalAssembly
open Matrix PureShimura2 PureShimura2.L MixedShimura3.S
open Siegel2 (MatrixFamily IsInfinitesimallySymplectic siegelProof hcLe2 coefficientNorm2 CoordinateFamily)
open MixedShimura2 (toSubmodule2 scaledBoxBudget LieBlockAlgebraStatement IsPowerProductForm ReducedFourVertexData)
variable {n g r : ℕ} {𝔲 : MixedShimura2.Sub r} {D : ActionCompatibilityData n} {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} {τ : CoordinateFamily g} {x y : Vec2 n ℝ} {a : MatrixFamily g ℝ}

theorem trace_congr_posDef_pos {ι κ : Type} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (h : Q.PosDef) {V : Matrix ι κ ℝ} (z : V ≠ 0) :
    0 < (Vᵀ * Q * V).trace := by
  obtain ⟨j, c⟩ : ∃ j, V.col j ≠ 0 := by_contra fun c => z (Matrix.ext fun i j => congrFun (not_not.1 fun q => c ⟨j, q⟩) i)
  rw [Matrix.mul_assoc]
  exact Finset.sum_pos' (fun j _ => h.posSemidef.dotProduct_mulVec_nonneg (V.col j)) ⟨j, Finset.mem_univ j, h.dotProduct_mulVec_pos c⟩
theorem eq_zero_of_central_symplectic (h : IsInfinitesimallySymplectic a) (c : ∀ b, IsInfinitesimallySymplectic b → a * b = b * a) : a = 0 := matrix_ext_of_mul_vec fun u => by
  have j := J_squared (Fin g) ℝ
  have e := c (vecMulVec u u * J (Fin g) ℝ) (by simp [IsInfinitesimallySymplectic, J_transpose, mul_assoc])
  have e' : a * vecMulVec u u + vecMulVec u u * aᵀ = 0 := by
    rw [IsInfinitesimallySymplectic] at h
    linear_combination (norm := noncomm_ring) (a * vecMulVec u u + vecMulVec u u * aᵀ) * j - e * J (Fin g) ℝ - vecMulVec u u * h * J (Fin g) ℝ
  have := congrArg (fun A => u ⬝ᵥ A *ᵥ a *ᵥ u) e'
  simp only [add_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    zero_mulVec, dotProduct_zero, dotProduct_mulVec u aᵀ, vecMul_transpose] at this
  have p : ∀ w : Siegel2.SymplecticIndex g → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain q | q := mul_eq_zero.1 (show (a *ᵥ u) ⬝ᵥ (a *ᵥ u) * (u ⬝ᵥ u) = 0 by
    nlinarith [mul_nonneg (p (a *ᵥ u)) (p u), mul_self_nonneg (u ⬝ᵥ a *ᵥ u)]) <;> simp [dotProduct_self_eq_zero.1 q]
theorem block_matrix_reindex (c : ℝ) (a : MatrixFamily g ℝ) : toSubmodule2 c a (0 : IsPowerProductForm g r ℝ) 0 =
    reindex (MixedShimura2.e3 g r) (MixedShimura2.e3 g r) (fromBlocks a 0 0 (fromBlocks (-c • 1) 0 0 (c • 1))) := by simp [toSubmodule2, MixedShimura2.matrixBlock]
theorem block_transpose_adjoint {q a' : MatrixFamily g ℝ} (e : aᵀ * q = -(q * a')) (c : ℝ) :
    (toSubmodule2 c a (0 : IsPowerProductForm g r ℝ) 0)ᵀ * reindex (MixedShimura2.e3 g r) (MixedShimura2.e3 g r) (fromBlocks q 0 0 1) =
      -(reindex (MixedShimura2.e3 g r) (MixedShimura2.e3 g r) (fromBlocks q 0 0 1) * toSubmodule2 (-c) a' 0 0) := by
  simp only [block_matrix_reindex, transpose_submatrix, reindex_apply, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (MixedShimura2.e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (MixedShimura2.e3 g r).surjective j <;> simp [e]
def coordY (ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ) (τ : CoordinateFamily g) (y : Vec2 n ℝ) : Prop := τ ∈ siegelProof g ∧ growthRate ρ ℝ y = toSubmodule2 0 ((2 : ℝ)⁻¹ • hcLe2 τ) 0 0
namespace RepresentationData
variable (P : RepresentationData 𝔲 D ρ)
include P
theorem exists_pos_def_adjoint_pairing {Q : MatrixFamily (g + r) ℝ} (h : Q.PosDef) : ∃ H : SquareMatrix n ℝ, H.PosDef ∧
    ∀ x x', (growthRate ρ ℝ x)ᵀ * Q = -(Q * growthRate ρ ℝ x') → (ad D.L ℝ x)ᵀ * H = -(H * ad D.L ℝ x') := by
  obtain ⟨H, e⟩ : ∃ H : SquareMatrix n ℝ, ∀ u v, u ⬝ᵥ H *ᵥ v = ((growthRate ρ ℝ u)ᵀ * Q * growthRate ρ ℝ v * Q⁻¹).trace :=
    ⟨of fun i j => ((hqMem3 ℝ (ρ (Pi.single i 1)))ᵀ * Q * hqMem3 ℝ (ρ (Pi.single j 1)) * Q⁻¹).trace, fun u v => by
      simp only [extended_representation_eq_sum, transpose_sum, transpose_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, dotProduct, mulVec, of_apply,
        smul_eq_mul, mul_comm (v _)]⟩
  have s : Qᵀ = Q := h.1
  have s' : Q⁻¹ᵀ = Q⁻¹ := h.inv.1
  have i := mul_nonsing_inv Q h.det_pos.ne'.isUnit
  have i' := mul_eq_one_comm.1 i
  refine ⟨H, PosDef.of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial _).trans (matrix_ext_of_dot_mul_vec fun u v => ?_)) fun u z => ?_,
    fun x x' q => matrix_ext_of_dot_mul_vec fun u v => ?_⟩
  · rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, e, e, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, s, s']
    rw [trace_mul_comm, mul_assoc _ Q]
  · let f := reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := g + r) (n := g + r))
    have := LT.A.trace_mul_neg (Q := f Q) (A := f (growthRate ρ ℝ u)) (B := f (-(Q⁻¹ * (growthRate ρ ℝ u)ᵀ * Q))) (h.submatrix finSumFinEquiv.symm.injective)
      (by rw [show (f (growthRate ρ ℝ u))ᵀ = f (growthRate ρ ℝ u)ᵀ from rfl, ← map_mul, ← map_mul, ← map_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc, i,
        one_mul]) fun c => z (P.rep_injective ((f.map_eq_zero_iff.1 c).trans (map_zero _).symm))
    rw [← map_mul, show ∀ A, (f A).trace = A.trace from fun A => Equiv.sum_comp finSumFinEquiv.symm fun i => A i i, mul_neg, trace_neg,
      neg_neg_iff_pos, mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc] at this
    rwa [star_trivial, e]
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, e, e, P.rep_bracket2, P.rep_bracket2,
      eq_neg_iff_add_eq_zero, ← trace_add, ← sub_eq_zero.2 (trace_mul_comm ((growthRate ρ ℝ u)ᵀ * Q * growthRate ρ ℝ v * Q⁻¹) (growthRate ρ ℝ x)ᵀ), ← trace_sub,
      transpose_sub, transpose_mul, transpose_mul]
    generalize (growthRate ρ ℝ u)ᵀ = U, (growthRate ρ ℝ x)ᵀ = X, Q⁻¹ = Q' at *
    refine congrArg trace ?_
    linear_combination (norm := noncomm_ring) U * q * growthRate ρ ℝ v * Q' - U * Q * growthRate ρ ℝ v * (Q' * q * Q' - Q' * X * i - i' * growthRate ρ ℝ x' * Q')
theorem is_integral_saturated (M : LieBlockAlgebraStatement) (l : coefficientNorm2) (h : coordY ρ τ y) : IsHodgeGenerator D y := by
  obtain ⟨matX, xs, hXSpec, -⟩ := (l g).1 τ h.1
  have e := h.2
  rw [Siegel2.extendModuli] at hXSpec
  generalize hcLe2 τ = X at matX xs hXSpec e
  have hXMulXMul : ∀ {κ : Type} (B : Matrix (Siegel2.SymplecticIndex g) κ ℝ), X * (X * B) = -B := fun B => by
    rw [← Matrix.mul_assoc, matX, Matrix.neg_mul, Matrix.one_mul]
  have hGrowthRateTransform : ∀ {x c a v S}, growthRate ρ ℝ x = toSubmodule2 c a v S →
      growthRate ρ ℝ (ad D.L ℝ y *ᵥ x) = toSubmodule2 0 ((2 : ℝ)⁻¹ • (X * a - a * X)) ((2 : ℝ)⁻¹ • (X * v)) 0 := fun q => by
    rw [P.rep_bracket_blocks M e q]; simp [scaledBoxBudget, smul_sub]
  have hGrowthRateZeroBlocks : ∀ {x c a}, growthRate ρ ℝ x = toSubmodule2 c a 0 0 → growthRate ρ ℝ (twistMatrix D.L y *ᵥ x) = toSubmodule2 c (-(X * a * X)) 0 0 := fun q => by
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, hGrowthRateTransform (hGrowthRateTransform q), q, blocks_smul M,
      blocks_add M, blocks_eq_iff M]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hXMulXMul, matX]
    exact ⟨by simp, by rw [mul_neg_one]; module, by simp, by simp⟩
  have hMatrixCondition := (P.mem_grade_zero_iff_diagonal_blocks M).2 ⟨_, _, e⟩
  refine ⟨hMatrixCondition, fun x m => ?_, ⟨fun i => ∑ j, hqMem3 ℝ (ρ (Pi.single i 1)) (MixedShimura2.e3 g r (.inr (.inl j))) (MixedShimura2.e3 g r (.inr (.inr j))),
    fun v m => ?_⟩, fun s m => P.rep_injective ?_⟩
  · obtain ⟨c, a, q⟩ := (P.mem_grade_zero_iff_diagonal_blocks M).1 m
    refine ⟨P.rep_injective ?_, fun x0 k => ?_⟩
    · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, map_neg, hGrowthRateTransform (hGrowthRateTransform (hGrowthRateTransform q)), hGrowthRateTransform q, blocks_neg M,
        blocks_eq_iff M]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hXMulXMul, matX, mul_neg, neg_mul, mul_one]
      exact ⟨by simp, by module, by simp, by simp⟩
    obtain ⟨H, hp, ha⟩ := P.exists_pos_def_adjoint_pairing (Q := reindex (MixedShimura2.e3 g r) (MixedShimura2.e3 g r) (fromBlocks (-(J (Fin g) ℝ * X)) 0 0 1)) (PosDef.submatrix
      (PosDef.of_dotProduct_mulVec_pos (isHermitian_fromBlocks_iff.2 ⟨hXSpec.1, by simp, by simp, isHermitian_one⟩) fun u z => by
        rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
        simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
        by_cases c : u ∘ Sum.inl = 0
        · simpa [c] using PosDef.one.dotProduct_mulVec_pos (x := u ∘ Sum.inr) fun d => z (funext (Sum.rec (congrFun c) (congrFun d)))
        · exact add_pos_of_pos_of_nonneg (hXSpec.dotProduct_mulVec_pos c) (PosDef.one.posSemidef.dotProduct_mulVec_nonneg _))
      (MixedShimura2.e3 g r).symm.injective)
    have hGrowthRateForm := (P.toFamily2 M q).1
    obtain ⟨z, rfl, q'⟩ : ∃ z, x = z - c • splitting_map ℝ D.w ∧ growthRate ρ ℝ z = toSubmodule2 0 a 0 0 := ⟨x + c • splitting_map ℝ D.w, by simp, by
      rw [map_add, map_smul, q, P.scaledEntry2 M, blocks_smul M, blocks_add M]; simp⟩
    have a1 := ha z (twistMatrix D.L y *ᵥ z) (by
      rw [q', hGrowthRateZeroBlocks q']
      simpa using block_transpose_adjoint (r := r) (a' := -(X * a * X)) (by
        rw [IsInfinitesimallySymplectic] at hGrowthRateForm; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * matX * a * X - hGrowthRateForm * X) 0)
    have a2 := ha (splitting_map ℝ D.w) (-splitting_map ℝ D.w) (by
      rw [map_neg, P.scaledEntry2 M, blocks_neg M]; simpa using block_transpose_adjoint (r := r) (a := 0) (a' := 0) (by simp) (-1))
    have t : ∀ u, (twistMatrix D.L y *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ splitting_map ℝ D.w = u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ splitting_map ℝ D.w := fun u => by
      rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, ad_orthogonal_grading_vector, smul_zero, add_zero]
    have hZKillingSplitZero : z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ splitting_map ℝ D.w = 0 := by
      have u := hp.det_pos.ne'.isUnit
      have := t z
      rw [killing_eq_trace_ad_mul z, ← trace_transpose, transpose_mul, ← mul_nonsing_inv_cancel_right H (_ * _) u, mul_assoc _ _ H, a1, mul_neg,
        ← mul_assoc, a2, ad_neg, mul_neg, neg_neg, neg_mul, trace_neg, mul_assoc H, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u,
        ← killing_eq_trace_ad_mul, killing_symm (splitting_map ℝ D.w), t] at this
      linarith
    have hCMulKillingSplitZero : c * (splitting_map ℝ D.w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ splitting_map ℝ D.w) = 0 := by simpa [hZKillingSplitZero] using k
    have hSplitFixed : twistMatrix D.L y *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w := P.rep_injective (by rw [hGrowthRateZeroBlocks (P.scaledEntry2 M), P.scaledEntry2 M]; simp)
    have := LT.A.trace_mul_neg hp a1 fun c0 => x0 (by
      obtain rfl : a = 0 := eq_zero_of_central_symplectic hGrowthRateForm fun b hb => by
        obtain ⟨u, p⟩ := P.jet_block_map_eq_top M 0 hb 0 isSymm_zero
        have := P.rep_bracket_blocks M q' p
        rw [c0, zero_mulVec, map_zero, ← blocks_zero M, blocks_eq_iff M] at this
        exact sub_eq_zero.1 this.2.1.symm
      refine P.rep_injective (q.trans (.trans ((blocks_eq_iff M).2 ⟨(mul_eq_zero.1 hCMulKillingSplitZero).symm.imp_left fun hKillingSplitZero => ?_, rfl, rfl, rfl⟩)
        ((blocks_zero M).trans (map_zero _).symm)))
      obtain ⟨u, p⟩ := P.jet_block_map_eq_top M (0 : ℝ) exists_representation_and_projection 0 isSymm_one
      have := P.rep_bracket_blocks M (P.scaledEntry2 M) p
      rw [show ad D.L ℝ (splitting_map ℝ D.w) = 0 from by_contra fun c1 => (LT.A.trace_mul_neg hp a2 c1).ne (by
        rw [← killing_eq_trace_ad_mul, mulVec_neg, dotProduct_neg, hKillingSplitZero, neg_zero]), zero_mulVec, map_zero, ← blocks_zero M, blocks_eq_iff M] at this
      exact by_contra fun hDimNeZero => by simpa [scaledBoxBudget] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero hDimNeZero⟩) ⟨0, Nat.pos_of_ne_zero hDimNeZero⟩)
    rw [← killing_eq_trace_ad_mul] at this
    change _ ⬝ᵥ (_ * twistMatrix D.L y) *ᵥ _ < 0
    rw [← mulVec_mulVec, mulVec_sub, mulVec_smul, hSplitFixed, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, k, sub_dotProduct,
      smul_dotProduct, killing_symm (splitting_map ℝ D.w), t, hZKillingSplitZero]
    simpa using this
  · obtain ⟨V, q⟩ := (P.mem_grade_one_iff_vector_block M).1 m
    refine ⟨P.rep_injective ?_, fun v0 => ?_⟩
    · rw [smul_mulVec, pow_two, ← mulVec_mulVec, map_smul, map_neg, hGrowthRateTransform (hGrowthRateTransform q), q, blocks_neg M, blocks_smul M, blocks_eq_iff M]
      exact ⟨by simp, by simp, by rw [Matrix.mul_smul, hXMulXMul]; module, by simp⟩
    have := trace_congr_posDef_pos hXSpec (V := V) fun c => v0 (P.rep_injective (by rw [q, c, blocks_zero M, map_zero]))
    refine this.trans_eq (.trans ?_ (?_ : ∑ j, growthRate ρ ℝ (ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v) (MixedShimura2.e3 g r (.inr (.inl j)))
      (MixedShimura2.e3 g r (.inr (.inr j))) = _))
    · simp only [P.rep_bracket_blocks M q (hGrowthRateTransform q), blocks_corner_entry]
      refine congrArg trace ?_
      simp only [scaledBoxBudget, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Vᵀ,
        eq_neg_of_add_eq_zero_left xs, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
      module
    · simp only [extended_representation_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm.trans (by simp only [mul_comm])
  · obtain ⟨S, q⟩ := (P.mem_grade_two_iff_central_block M).1 m
    rw [hGrowthRateTransform q, map_zero, ← blocks_zero M]; simp
end RepresentationData
end MixedShimura3.FinalAssembly
