/- Reading edition
Proves matrix identities for the period map, including how determinants and imaginary
parts transform, how automorphisms preserve kernels, and how flattened tensors interact
with adjoint actions and pairings.
-/

import P.Shimura.P.PeriodFrameLinearAlgebra
import P.Shimura.S.SymplecticEmbeddingOfDomain
import P.Shimura.G.GradedAutomorphismsOfHermitianDomain
import P.Shimura.I.IntegralLiftsOfAutomorphisms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.PeriodFrames MixedDatum
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic periodGraphQuotient periodGraphInclusion hcLe2)
open MixedShimura2 (toSubmodule2 scaledBoxBudget IsPowerProductForm ReducedFourVertexData LieBlockAlgebraStatement e3 local_rules tau2)
open MixedShimura3.ProjectiveVarieties2 (valClosure IsColumnSplitting)
open MixedShimura3.EmbeddingCompatibility (scalarExtensionRepresentation lieEmbed_bracket)
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ x y : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲) {A : SquareMatrix n ℝ}

theorem alpha_add_three_le_two_pow_I_two : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem norm_det_sq_mul_im_det (l : Siegel2.coefficientNorm2) {τ τ' : CoordinateFamily g} (t : τ ∈ Siegel2.siegelProof g) (t' : τ' ∈ Siegel2.siegelProof g) {γ : MatrixFamily g ℝ} (d : γ.det ^ 2 = 1)
    (h : local_rules γ * local_rules (hcLe2 τ') = local_rules (hcLe2 τ) * local_rules γ) :
    ‖(periodGraphQuotient τ * local_rules γ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g)).det‖ ^ 2 * (τ'.map im).det = (τ.map im).det := by
  have c : ∀ τ ∈ Siegel2.siegelProof g, local_rules (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ := fun τ t => (((l g).1 τ t).2.2.2.2 _).2 rfl
  have z : periodGraphQuotient τ * local_rules γ * periodGraphInclusion τ' = 0 := by
    have := graph_quotient_mul_symplectic_lie t.1 (isInfinitesimallySymplectic_map ofRealHom ((l g).1 τ t).2.1)
    erw [c τ t, transpose_smul, Matrix.smul_mul, ← graph_quotient_eq_transpose_mul_J t.1] at this
    have k : periodGraphQuotient τ * (local_rules (hcLe2 τ) * local_rules γ) * periodGraphInclusion τ' = I • (periodGraphQuotient τ * local_rules γ * periodGraphInclusion τ') := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, c τ' t', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    erw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, neg_eq_iff_add_eq_zero, ← add_smul,
      ← two_mul] at k
    exact (smul_eq_zero.1 k).resolve_left alpha_add_three_le_two_pow_I_two
  generalize hm : periodGraphQuotient τ * local_rules γ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) = m
  have e1 : periodGraphQuotient τ * local_rules γ = m * periodGraphQuotient τ' := by
    rw [← fromCols_toCols (periodGraphQuotient τ * local_rules γ)] at z hm ⊢
    rw [periodGraphInclusion, fromCols_mul_fromRows, Matrix.mul_one] at z
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hm
    rw [periodGraphQuotient.eq_1 τ', mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← hm, eq_neg_of_add_eq_zero_right z]
  have o : ∀ τ : CoordinateFamily g, (periodGraphQuotient τ).map (starRingEnd ℂ) = periodGraphQuotient (τ.map (starRingEnd ℂ)) := fun τ => by
    ext i (j | j) <;> simp [periodGraphQuotient, one_apply]
  have e2 := congrArg (·.map (starRingEnd ℂ)) e1
  simp only [Matrix.map_mul, o, show (local_rules γ).map (starRingEnd ℂ) = local_rules γ from Matrix.ext fun _ _ => conj_ofReal _] at e2
  have dt : ∀ τ : CoordinateFamily g, (fromRows (periodGraphQuotient τ) (periodGraphQuotient (τ.map (starRingEnd ℂ)))).det = (2 * I) ^ g * (τ.map im).det := fun τ => by
    rw [periodGraphQuotient, periodGraphQuotient, fromRows_fromCols_eq_fromBlocks, det_fromBlocks_one₁₁, show _ - _ = (2 * I) • local_rules (τ.map im) from
      Matrix.ext fun i j => by simp [local_rules, Complex.ext_iff, ← two_mul], det_smul, Fintype.card_fin]
    exact congrArg _ (ofRealHom.map_det _).symm
  have e3 : fromRows (periodGraphQuotient τ) (periodGraphQuotient (τ.map (starRingEnd ℂ))) * local_rules γ =
      fromBlocks m 0 0 (m.map (starRingEnd ℂ)) * fromRows (periodGraphQuotient τ') (periodGraphQuotient (τ'.map (starRingEnd ℂ))) := by
    rw [fromRows_mul, e1, e2, fromBlocks_mul_fromRows]; simp
  have hNormDetEq := congrArg (fun X => ‖det X‖) e3
  simp only [det_mul, dt, det_fromBlocks_zero₂₁, norm_mul, norm_real, Real.norm_of_nonneg t.2.det_pos.le,
    Real.norm_of_nonneg t'.2.det_pos.le, show (local_rules γ).det = γ.det from (ofRealHom.map_det _).symm,
    show (m.map (starRingEnd ℂ)).det = starRingEnd ℂ m.det from ((starRingEnd ℂ).map_det _).symm, norm_conj,
    show ‖γ.det‖ = 1 from (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, d, norm_one])] at hNormDetEq
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero g alpha_add_three_le_two_pow_I_two)) (by linarith)

theorem of_real_mul_vec_star {m : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : local_rules X *ᵥ star x = star (local_rules X *ᵥ x) := by ext; simp [local_rules, mulVec, dotProduct]
theorem transfer_mul_add_star (m : μ ∈ hermitianDomain2 D μ₀) : jNumeratorPoly2 D ℂ *ᵥ (μ + star μ) = -splitting_map ℂ D.w := by
  obtain ⟨y, v, s, h, hCond, hs, o⟩ := connectedComponentIn_subset _ _ m
  have := (liftPair_coordinate_components h hCond hs).1
  rw [← show μ = periodPoint D y v s from o, ← map_projZero ofRealHom] at this
  erw [mulVec_add, ← map_projZero ofRealHom, of_real_mul_vec_star, this]
  ext; simp [permutationTags, MixedShimura3.splitting_map]; ring
theorem hiBound3 (h₀ : μ₀ ∈ periodPoints2 D) (h : IsAut2 D μ₀ A) (o : jNumeratorPoly2 D ℂ *ᵥ y = 0) : jNumeratorPoly2 D ℂ *ᵥ local_rules A *ᵥ y = 0 := by
  have p := transfer_mul_add_star (mem_connectedComponentIn h₀)
  have p' := transfer_mul_add_star (isAut_mulVec_mem_domain h (mem_connectedComponentIn h₀))
  rw [← of_real_mul_vec_star, ← mulVec_add] at p'
  generalize μ₀ + star μ₀ = x at p p'
  have k : ∀ x z, jNumeratorPoly2 D ℂ *ᵥ x = -splitting_map ℂ D.w → jNumeratorPoly2 D ℂ *ᵥ ad D.L ℂ x *ᵥ z = 0 := fun x z p => by
    rw [(minimalBreakpoints x z).1, p, ad_neg, neg_mulVec, show ad D.L ℂ (splitting_map ℂ D.w) *ᵥ _ = _ from proj_zero_mul_vec_mem_grade_zero z]; simp
  have d := exists_scaled_trace_projection (D := D) (ad D.L ℂ x *ᵥ hMulBound6 D ℂ *ᵥ y)
  rw [k _ _ p, (minimalBreakpoints x _).2.1, p, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one y)).1, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one y)).2.1, ad_neg, neg_mulVec,
    show ad D.L ℂ (splitting_map ℂ D.w) *ᵥ _ = _ from proj_one_mul_vec_mem_grade_one y, mulVec_zero] at d
  have s := add_mem (rho_inv_mul_rho (D := D) (ad D.L ℂ x *ᵥ hMulBound6 D ℂ *ᵥ y)) (rho_inv_mul_rho y)
  rw [show y = BinaryPolynomial2 D ℂ *ᵥ ad D.L ℂ x *ᵥ hMulBound6 D ℂ *ᵥ y + BinaryPolynomial2 D ℂ *ᵥ y - ad D.L ℂ x *ᵥ hMulBound6 D ℂ *ᵥ y by
    linear_combination (norm := module) o - d - exists_scaled_trace_projection (D := D) y, mulVec_sub, S.hFixC h.2.2.1 s, (hasHomRep_iff_complexify.1 h.2.1).monoElt, mulVec_sub, k _ _ p',
      (projections_of_mem_grade_two s).1, sub_zero]
theorem alpha_mul_vec_eq_zero_iff : hqMem3 ℂ e.α *ᵥ x = 0 ↔ jNumeratorPoly2 D ℂ * ad D.L ℂ x = 0 :=
  ⟨fun h => matrix_ext_of_map_dual_eq fun φ => by
    rw [← ratCast_projZero, map_rat_matrix_mul, S.functional_comp_ad_mulVec, (ProjectiveVarieties2.alpha_eq_zero_iff_projected_ad_zero e).1 (by rw [← dual_comp_ratCast_mulVec, h]; exact funext fun _ => map_zero φ), Matrix.map_zero _ (map_zero φ)],
  fun h => eq_zero_of_dual_comp fun φ => by rw [dual_comp_ratCast_mulVec, ProjectiveVarieties2.alpha_eq_zero_iff_projected_ad_zero, ← S.functional_comp_ad_mulVec, ← map_rat_matrix_mul, ratCast_projZero, h, Matrix.map_zero _ (map_zero φ)]⟩
theorem alpha_mul_ad_comm (x : Vec2 n ℂ) : hqMem3 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (hqMem3 ℂ e.α *ᵥ x) * hqMem3 ℂ e.α :=
  matrix_ext_of_mul_vec fun y => by simpa only [mulVec_mulVec] using EmbeddingCompatibility.alpha_ad_mulVec e x y
theorem exists_conjugating_matrix (h₀ : μ₀ ∈ periodPoints2 D) (h : IsAut2 D μ₀ A) : ∃ δ δ' : SquareMatrix B.D.n ℂ, hqMem3 ℂ e.α * local_rules A = δ * hqMem3 ℂ e.α ∧ δ * δ' = 1 ∧ harm B.D.L δ ∧ δᴴ = δᵀ := by
  obtain ⟨s, hs⟩ := ProjectiveVarieties2.filteredWindow e
  replace hs : hqMem3 ℂ e.α * hqMem3 ℂ s = 1 := by rw [← ratCastMatrix_mul2, hs, ratCastMatrix_one]
  obtain ⟨hm, i⟩ : harm D.L (local_rules A) ∧ local_rules A * local_rules A⁻¹ = 1 := EmbeddingCompatibility.aut_preserves_and_inverse h
  have al : hqMem3 ℂ e.α * local_rules A = hqMem3 ℂ e.α * local_rules A * hqMem3 ℂ s * hqMem3 ℂ e.α := matrix_ext_of_mul_vec fun v => by
    have := (alpha_mul_vec_eq_zero_iff e).1 (show hqMem3 ℂ e.α *ᵥ (v - hqMem3 ℂ s *ᵥ hqMem3 ℂ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, alpha_mul_vec_eq_zero_iff, hm.ad_mulVec_eq_conj i]
    exact matrix_ext_of_mul_vec fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact hiBound3 h₀ h (by rw [mulVec_mulVec, this, zero_mulVec])
  refine ⟨_, hqMem3 ℂ e.α * (local_rules A⁻¹ * hqMem3 ℂ s), al, ?_, fun y => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← al, Matrix.mul_assoc, ← Matrix.mul_assoc (local_rules A), i, Matrix.one_mul, hs]
  · have := alpha_mul_ad_comm e (hqMem3 ℂ s *ᵥ y)
    rw [mulVec_mulVec, hs, one_mulVec] at this
    rw [← Matrix.mul_one (_ * ad _ _ y), ← hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ad _ _ y), ← this, ← Matrix.mul_assoc, ← al,
      Matrix.mul_assoc _ (local_rules A), hm, ← Matrix.mul_assoc, alpha_mul_ad_comm]
    simp only [Matrix.mul_assoc, mulVec_mulVec]
  · ext; simp [mul_apply, hqMem3, local_rules]

def flattenMatrix (x : Vec2 n ℂ) : IsPowerProductForm g r ℂ := of fun i j => (hqMem3 ℂ (valClosure e j) *ᵥ x) i
theorem flatten_eq_of_block_eq {c a v S} (h : scalarExtensionRepresentation e ℂ x = toSubmodule2 c a v S) : flattenMatrix e x = v := matrix_ext_of_map_dual_eq fun φ => Matrix.ext fun i j => by
  have := congrFun (dual_comp_ratCast_mulVec φ (valClosure e j) x) i
  rw [ProjectiveVarieties2.mul_vec_eq_translation_block_column] at this
  exact this.trans ((congrFun₂ ((EmbeddingCompatibility.lieEmbed_map e φ.toAddMonoidHom x).trans (EmbeddingCompatibility.lieEmbed_rat e _)) _ _).symm.trans (congrArg φ ((congrFun₂ h _ _).trans (PeriodFrames.block_apply_inl_inr_inr ..))))
variable (a : OptimalSubvarietyInputs) (exists_decomp3 : ∀ {x}, jNumeratorPoly2 D ℂ *ᵥ x = 0 → ∃ S, scalarExtensionRepresentation e ℂ x = toSubmodule2 0 0 (flattenMatrix e x) S)
include a exists_decomp3
theorem period_action_on_flatten (m : μ ∈ hermitianDomain2 D μ₀) (o : jNumeratorPoly2 D ℂ *ᵥ x = 0) (j) :
    local_rules (hcLe2 (tau2 (e.σ μ).1)) *ᵥ hqMem3 ℂ (valClosure e j) *ᵥ x = hqMem3 ℂ (valClosure e j) *ᵥ ((2 * I) • ad D.L ℂ μ *ᵥ x + I • x) := by
  obtain ⟨S, h⟩ := exists_decomp3 o
  have := (lieEmbed_bracket e ((2 * I) • μ) x).symm
  rw [map_smul, ← (EmbeddingCompatibility.point2 e m).2.2.2, (a.l.hMFourth g r _ (EmbeddingCompatibility.point2 e m).1).2.2.1, h, ((a.l.hML2 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2
    (show IsInfinitesimallySymplectic (local_rules (hcLe2 (tau2 (e.σ μ).1))) from isInfinitesimallySymplectic_map ofRealHom ((a.G.f.hCoefficientNorm g).1 _ (EmbeddingCompatibility.point2 e m).1.2).2.1) exists_representation_and_projection, ad_smul, smul_mulVec] at this
  funext i
  have := congrFun₂ (flatten_eq_of_block_eq e this.symm) i j
  simp only [Matrix.zero_mul, sub_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply, flattenMatrix, of_apply, eq_sub_iff_add_eq] at this
  rw [mulVec_add, mulVec_smul _ I]
  exact this.symm
theorem flatten_pairing_eq (o : jNumeratorPoly2 D ℂ *ᵥ x = 0) (o' : jNumeratorPoly2 D ℂ *ᵥ y = 0) (j) : (hqMem3 ℂ (valClosure e j) *ᵥ x) ⬝ᵥ (-J (Fin g) ℂ) *ᵥ hqMem3 ℂ (valClosure e j) *ᵥ y =
    2⁻¹ * scalarExtensionRepresentation e ℂ (ad D.L ℂ x *ᵥ y) (e3 g r (.inr (.inl j))) (e3 g r (.inr (.inr j))) := by
  obtain ⟨S, h⟩ := exists_decomp3 o
  obtain ⟨S', h'⟩ := exists_decomp3 o'
  rw [lieEmbed_bracket, h, h', ((a.l.hML2 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 exists_representation_and_projection exists_representation_and_projection, show toSubmodule2 _ _ _ _ _ _ = scaledBoxBudget (flattenMatrix e x) (flattenMatrix e y) j j by simp [toSubmodule2, MixedShimura2.matrixBlock],
    scaledBoxBudget, Matrix.sub_apply, ← transpose_apply ((flattenMatrix e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, Matrix.neg_apply]
  exact (show ∀ t : ℂ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _
theorem indicatorWeight (h₀ : μ₀ ∈ periodPoints2 D) (h : IsAut2 D μ₀ A) : ∃ γ : MatrixFamily g ℝ, γ.det ^ 2 = 1 ∧ (∀ x, jNumeratorPoly2 D ℂ *ᵥ x = 0 → flattenMatrix e (local_rules A *ᵥ x) = local_rules γ * flattenMatrix e x) ∧
    ∀ μ ∈ hermitianDomain2 D μ₀, local_rules γ * local_rules (hcLe2 (tau2 (e.σ μ).1)) = local_rules (hcLe2 (tau2 (e.σ (local_rules A *ᵥ μ)).1)) * local_rules γ := by
  obtain ⟨F, hF⟩ := ProjectiveVarieties2.exists_column_splitting e a
  obtain ⟨γ, eγ⟩ : ∃ γ : MatrixFamily g ℝ, local_rules γ = ∑ j, hqMem3 ℂ (valClosure e j) * local_rules A * hqMem3 ℂ (F j) :=
    ⟨∑ j, hqMem3 ℝ (valClosure e j) * A * hqMem3 ℝ (F j), by ext; simp [local_rules, hqMem3, mul_apply, Matrix.sum_apply]⟩
  have f1 : ∑ j, hqMem3 ℂ (valClosure e j) * hqMem3 ℂ (F j) = 1 := by
    simp only [← ratCastMatrix_mul2]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])
  have f2 : ∀ i j, hqMem3 ℂ (F i) * hqMem3 ℂ (valClosure e j) = if i = j then hMulBound6 D ℂ else 0 := fun i j => by
    rw [← ratCastMatrix_mul2, hF.2.2]
    split_ifs
    exacts [ratCast_projOne, Matrix.map_zero _ Rat.cast_zero]
  have hMulVecMem : ∀ j v, hqMem3 ℂ (F j) *ᵥ v ∈ G D ℂ 1 := fun j v => by
    rw [show F j = hMulBound6 D ℚ * F j from matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, (projections_of_mem_grade_one (hF.2.1 j v)).2.1], ratCastMatrix_mul2, ratCast_projOne, ← mulVec_mulVec]
    exact proj_one_mul_vec_mem_grade_one _
  have hMulFixed : ∀ j, hqMem3 ℂ (valClosure e j) * hMulBound6 D ℂ = hqMem3 ℂ (valClosure e j) := fun j => by rw [← ratCast_projOne, ← ratCastMatrix_mul2, ProjectiveVarieties2.column_mul_grade_one_projection e a]
  have gc : ∀ j x, jNumeratorPoly2 D ℂ *ᵥ x = 0 → local_rules γ *ᵥ hqMem3 ℂ (valClosure e j) *ᵥ x = hqMem3 ℂ (valClosure e j) *ᵥ local_rules A *ᵥ x := fun j x o => by
    conv_rhs => rw [← exists_scaled_trace_projection (D := D) x, o, zero_add, mulVec_add, S.hFixC h.2.2.1 (rho_inv_mul_rho x), mulVec_add]
    rw [← hMulFixed, ← mulVec_mulVec (BinaryPolynomial2 D ℂ *ᵥ x), (projections_of_mem_grade_two (rho_inv_mul_rho x)).2.1, mulVec_zero, add_zero, hMulFixed, eγ, mulVec_mulVec, Matrix.sum_mul]
    rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, f2]
    exacts [by rw [if_pos rfl, mulVec_mulVec, mulVec_mulVec], by simp [o]]
  refine ⟨γ, ?_, fun x o => Matrix.ext fun i j => (congrFun (gc j x o) i).symm, fun μ m => matrix_ext_of_mul_vec fun v => ?_⟩
  swap
  · rw [← one_mulVec v, ← f1, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have o := (projections_of_mem_grade_one (hMulVecMem j v)).1
    simp only [← mulVec_mulVec]
    rw [period_action_on_flatten e a exists_decomp3 m o, gc _ _ o, period_action_on_flatten e a exists_decomp3 (isAut_mulVec_mem_domain h m) (hiBound3 h₀ h o), gc _ _ (by
      rw [mulVec_add, mulVec_smul, mulVec_smul, (minimalBreakpoints _ _).1, o]; simp), mulVec_add (local_rules A), mulVec_smul, mulVec_smul, (hasHomRep_iff_complexify.1 h.2.1).monoElt]
  have m := mem_connectedComponentIn h₀
  generalize hK : ∑ j, (valClosure e j * F j)ᵀ * -J (Fin g) ℚ * (valClosure e j * F j) = K
  have pd : (hqMem3 ℝ K * hcLe2 (tau2 (e.σ μ₀).1)).PosDef := by
    convert ProjectiveVarieties2.posDef_sum_conj (ProjectiveVarieties2.neg_symplectic_mul_period_posDef e a m) (E := fun j => hqMem3 ℝ (valClosure e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show hqMem3 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change hqMem3 ℝ _ * _ = _
    rw [ratCastMatrix_mul2 _ (valClosure e j * F j), ratCastMatrix_mul2 _ (-J _ ℚ), ProjectiveVarieties2.cast_transpose, mul_assoc, hF.column_section_commutes_period a h₀ m]
    simp only [mul_assoc]
  have hDetKNeZero : (hqMem3 ℂ K).det ≠ 0 := by
    rw [← map_rat_matrix ofRealHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ofReal_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ _).symm.trans_ne pd.det_pos.ne'))
  have hPreservesK : (local_rules γ)ᵀ * hqMem3 ℂ K * local_rules γ = hqMem3 ℂ K := by
    rw [← hK, show hqMem3 ℂ _ = _ from map_sum (Rat.castHom ℂ).mapMatrix _ _, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => matrix_ext_of_dot_mul_vec fun x y => ?_
    have o := fun x => (projections_of_mem_grade_one (hMulVecMem j x)).1
    have u : hqMem3 ℂ (valClosure e j) * hqMem3 ℂ (F j) * local_rules γ = hqMem3 ℂ (valClosure e j) * local_rules A * hqMem3 ℂ (F j) := by
      rw [eγ, Matrix.mul_assoc, Matrix.mul_sum]
      rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> simp only [← Matrix.mul_assoc (hqMem3 ℂ (F j)), f2]
      exacts [by rw [if_pos trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMulFixed], by simp [o.symm]]
    change _ ⬝ᵥ (_ * hqMem3 ℂ _ * _) *ᵥ _ = _ ⬝ᵥ hqMem3 ℂ _ *ᵥ _
    rw [ratCastMatrix_mul2 _ (valClosure e j * F j), ratCastMatrix_mul2 _ (-J _ ℚ), ProjectiveVarieties2.cast_transpose, show hqMem3 ℂ (-J (Fin g) ℚ) = -hqMem3 ℂ (J (Fin g) ℚ) from
      Matrix.ext fun _ _ => Rat.cast_neg _, ProjectiveVarieties2.cast_symplectic_form, ratCastMatrix_mul2, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (local_rules γ), u]
    simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    rw [flatten_pairing_eq e a exists_decomp3 (o _) (o _), flatten_pairing_eq e a exists_decomp3 (hiBound3 h₀ h (o _)) (hiBound3 h₀ h (o _)), ← (hasHomRep_iff_complexify.1 h.2.1).monoElt, S.hFixC h.2.2.1 (ad_mem_grade_two2 (hMulVecMem j x) (hMulVecMem j y))]
  replace hPreservesK := congrArg det hPreservesK
  rw [det_mul, det_mul, det_transpose, show (local_rules γ).det = γ.det from (ofRealHom.map_det _).symm] at hPreservesK
  exact_mod_cast mul_left_cancel₀ hDetKNeZero (show _ * (γ.det ^ 2 : ℂ) = _ * 1 by linear_combination hPreservesK)
end ShimuraComponentBounds.IsProductDecomp
