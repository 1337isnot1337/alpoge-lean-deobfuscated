/- Reading edition
Extends the rational representation to complex scalars, analyzes adjoint eigenspaces and
graded pieces, and proves rank invariance and transport formulas for frames.
-/

import P.Shimura.P.PeriodFrameLinearAlgebra
import P.Shimura.S.SymplecticRepresentationOfGrading
import P.PureShimura.H.HermitianDomainChartGeometry

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.PeriodFrames
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedDatum
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic periodGraphQuotient periodGraphInclusion)
open MixedShimura2 (toSubmodule2 scaledBoxBudget IsPowerProductForm ReducedFourVertexData LieBlockAlgebraStatement JacobiGroupLiftStatement MixedCoordinateStatement ComplexStructureEquivariance e3 local_rules)

variable {n g r k : ℕ} {D : ActionCompatibilityData n} {μ₀ μ x y s s' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
theorem indicator2 {P : Vec2 n ℂ → Prop} (h : ∀ x, P (splitting_map ℂ x)) (a : ∀ x y (t : ℂ), P x → P y → P (x + t • y)) (x : Vec2 n ℂ) : P x := by
  have z : P 0 := by convert h 0; ext; simp [splitting_map]
  rw [pi_eq_sum_univ' x]
  refine Finset.sum_induction _ _ (fun x y p q => by simpa using a x y 1 p q) z fun i _ => ?_
  have := a 0 _ (x i) z (h (Pi.single i 1))
  rw [zero_add] at this
  convert this; ext j; simp [splitting_map, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
def complexRho : Vec2 n ℂ →ₗ[ℂ] MatrixFamily (g + r) ℂ := Fintype.linearCombination ℂ fun i => MixedShimura2.toC (e.ρ (Pi.single i 1))
theorem complex_rho_map_rational_linear (φ : ℂ →ₗ[ℚ] ℚ) (x : Vec2 n ℂ) : (complexRho e x).map φ = e.ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp [complexRho, Fintype.linearCombination_apply, Matrix.sum_apply, MixedShimura2.toC, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
theorem complex_rho_on_rational (x : Vec2 n ℚ) : complexRho e (splitting_map ℂ x) = hqMem3 ℂ (e.ρ x) := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b; simp [complexRho, Fintype.linearCombination_apply, Matrix.sum_apply, MixedShimura2.toC, hqMem3, splitting_map]
theorem complex_rho_lie_bracket (x y : Vec2 n ℂ) : complexRho e (ad D.L ℂ x *ᵥ y) = complexRho e x * complexRho e y - complexRho e y * complexRho e x := by
  induction x using indicator2 with
  | h x =>
    refine matrix_ext_of_map_dual_eq fun φ => ?_
    rw [complex_rho_map_rational_linear, show ad D.L ℂ (splitting_map ℂ x) = hqMem3 ℂ (ad D.L ℚ x) from (ad_map_ringHom (Rat.castHom ℂ) x).symm, dual_comp_ratCast_mulVec, (e.monoElt x).2.2,
      Matrix.map_sub _ (map_sub φ), complex_rho_on_rational, map_rat_matrix_mul, map_dual_mul_ratCast, complex_rho_map_rational_linear]
  | a x z t p q =>
    rw [ad_add, ad_smul, add_mulVec, smul_mulVec, map_add, map_smul, p, q, map_add, map_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
theorem alpha_intertwines_ad (x : Vec2 n ℂ) : hqMem3 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (hqMem3 ℂ e.α *ᵥ x) * hqMem3 ℂ e.α :=
  matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, S.functional_comp_ad_mulVec, S.functional_comp_ad_mulVec, dual_comp_ratCast_mulVec, (e.monoElt _).2.1]
theorem alpha_preserves_lie_bracket (x y : Vec2 n ℂ) : hqMem3 ℂ e.α *ᵥ ad D.L ℂ x *ᵥ y = ad B.D.L ℂ (hqMem3 ℂ e.α *ᵥ x) *ᵥ hqMem3 ℂ e.α *ᵥ y := by
  rw [mulVec_mulVec, alpha_intertwines_ad, mulVec_mulVec]
theorem eq_zero_of_rho_alpha_zero (h : complexRho e x = 0) (h' : hqMem3 ℂ e.α *ᵥ x = 0) : x = 0 := eq_zero_of_dual_comp fun φ => e.inj.2.1 _
  (by rw [← complex_rho_map_rational_linear, h]; exact Matrix.map_zero _ (map_zero φ)) (by rw [← dual_comp_ratCast_mulVec, h']; exact funext fun _ => map_zero φ)
theorem inj (h : complexRho e x = complexRho e y) (h' : hqMem3 ℂ e.α *ᵥ x = hqMem3 ℂ e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_rho_alpha_zero e (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem complex_rho_and_low_eigenvectors (x : Vec2 n ℂ) : IsInfinitesimallySymplectic (complexRho e x) ∧ ∃ c : ℂ, ∀ j, complexRho e x *ᵥ MixedShimura2.low ℂ g j = -c • MixedShimura2.low ℂ g j := by
  induction x using indicator2 with
  | h x =>
    obtain ⟨a, c, b⟩ := (e.monoElt x).1
    rw [complex_rho_on_rational]
    refine ⟨isInfinitesimallySymplectic_map (Rat.castHom ℂ) a, -c, fun j => funext fun i => ?_⟩
    have := congrFun (b j) i
    simp [MixedShimura2.low, hqMem3, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  | a x z t p q =>
    obtain ⟨p, c, p'⟩ := p
    obtain ⟨q, c', q'⟩ := q
    rw [map_add, map_smul]
    refine ⟨?_, c + t * c', fun j => by rw [add_mulVec, smul_mulVec, p', q']; module⟩
    rw [IsInfinitesimallySymplectic, transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add,
      show _ + _ = _ from p, show _ + _ = _ from q, smul_zero, add_zero]
theorem exists_alpha_right_inverse : ∃ β : Matrix (Fin n) (Fin B.D.n) ℂ, hqMem3 ℂ e.α * β = 1 :=
  (exists_right_inverse_of_full_row_rank (e.inj.1.trans (Fintype.card_fin _).symm)).elim fun β b => ⟨hqMem3 ℂ β, by rw [← ratCastMatrix_mul2, b, ratCastMatrix_one]⟩
theorem alpha_vanishes_on_positive_grade (h : x ∈ G D ℂ (k + 1)) : hqMem3 ℂ e.α *ᵥ x = 0 := by
  obtain ⟨β, b⟩ := exists_alpha_right_inverse e
  have key : ∀ j, ∀ u ∈ G D ℂ j, (hqMem3 ℂ e.α *ᵥ x) ⬝ᵥ killingMatrix2 B.D.L ℂ *ᵥ hqMem3 ℂ e.α *ᵥ u = 0 := fun j u m => by
    have := killing_ad_mulVec_left (L := B.D.L) (hqMem3 ℂ e.α *ᵥ splitting_map ℂ D.w) (hqMem3 ℂ e.α *ᵥ x) (hqMem3 ℂ e.α *ᵥ u)
    rw [← alpha_preserves_lie_bracket, ← alpha_preserves_lie_bracket, show ad D.L ℂ (splitting_map ℂ D.w) *ᵥ x = _ from h, show ad D.L ℂ (splitting_map ℂ D.w) *ᵥ u = _ from m] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this ⊢; linear_combination this)).resolve_left
      (Nat.cast_ne_zero.2 (by omega) : ((k + 1 + j : ℕ) : ℂ) ≠ 0)
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero B.D.mem) (funext fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), killing_symm, ← one_mulVec (Pi.single i 1), ← b, ← mulVec_mulVec, ← exists_scaled_trace_projection (D := D) (β *ᵥ _)]
  simp only [mulVec_add, dotProduct_add, key _ _ (proj_zero_mul_vec_mem_grade_zero _), key _ _ (proj_one_mul_vec_mem_grade_one _), key _ _ (rho_inv_mul_rho _), add_zero, Pi.zero_apply]
theorem projection_zero_of_neg_eigenvector (a : ad D.L ℂ μ *ᵥ x = -x) (h : hqMem3 ℂ e.α *ᵥ x = 0) : jNumeratorPoly2 D ℂ *ᵥ x = 0 := by
  rw [← exists_scaled_trace_projection (D := D) x, mulVec_add, mulVec_add, alpha_vanishes_on_positive_grade e (proj_one_mul_vec_mem_grade_one x), alpha_vanishes_on_positive_grade e (rho_inv_mul_rho x), add_zero, add_zero] at h
  have : ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ x) * hqMem3 ℂ (jNumeratorPoly2 D ℚ) = 0 := matrix_ext_of_map_dual_eq fun φ => by
    rw [map_dual_mul_ratCast, S.functional_comp_ad_mulVec, Matrix.map_zero _ (map_zero φ)]
    refine matrix_ext_of_mul_vec fun v => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact e.inj.2.2.2 _ (by rw [← ratCast_projZero, dual_comp_ratCast_mulVec]; exact proj_zero_mul_vec_mem_grade_zero _) (by rw [← dual_comp_ratCast_mulVec, h]; exact funext fun _ => map_zero φ) _ (proj_zero_mul_vec_mem_grade_zero v)
  rw [ratCast_projZero] at this
  rw [← neg_eq_zero, ← mulVec_neg, ← a, (minimalBreakpoints μ x).1, ad_mul_vec_antisymm, mulVec_mulVec, this, zero_mulVec, neg_zero]
section
variable (M : LieBlockAlgebraStatement)
include M
theorem exists_complex_rho_block_decomposition (x : Vec2 n ℂ) : ∃ c a v S, IsInfinitesimallySymplectic a ∧ complexRho e x = toSubmodule2 c a v S := by
  obtain ⟨p, c, q⟩ := complex_rho_and_low_eigenvectors e x
  obtain ⟨a, v, S, h, -, h'⟩ := ((M g r).2.1 ℂ _ c).1 ⟨p, q⟩
  exact ⟨c, a, v, S, h, h'⟩
theorem complex_rho_weight_action {c a v S} (p : IsInfinitesimallySymplectic a) (h : complexRho e x = toSubmodule2 c a v S) : complexRho e (W D ℂ *ᵥ x) = toSubmodule2 0 0 v ((2 : ℂ) • S) := by
  have : complexRho e (splitting_map ℂ D.w) = toSubmodule2 (-1) 0 0 0 := by
    rw [complex_rho_on_rational, e.inj.2.2.1, hqMem3, Matrix.map_neg _ Rat.cast_neg, ← neg_one_smul ℂ, MixedShimura2.lowerRightBlock2,
      show Matrix.map _ Rat.cast = _ from map_blockMatrix (Rat.castHom ℂ) _ _ _ _, smul_block_matrix _ _ _ _ M]
    simp
  rw [W, complex_rho_lie_bracket, this, h, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 exists_representation_and_projection p]
  simp [scaledBoxBudget]
theorem complex_rho_grade_one_blocks (h : x ∈ G D ℂ 1) : ∃ v S, complexRho e x = toSubmodule2 0 0 v S := by
  obtain ⟨c, a, v, S, p, q⟩ := exists_complex_rho_block_decomposition e M x
  exact ⟨_, _, by rw [← complex_rho_weight_action e M p q, mem_grade_iff2.1 h, Nat.cast_one, one_smul]⟩
theorem complex_rho_grade_two_blocks (h : x ∈ G D ℂ 2) : ∃ S, complexRho e x = toSubmodule2 0 0 0 S := by
  obtain ⟨c, a, v, S, p, q⟩ := exists_complex_rho_block_decomposition e M x
  have b := complex_rho_weight_action e M p q
  rw [mem_grade_iff2.1 h, map_smul, Nat.cast_ofNat] at b
  obtain rfl : v = 0 := Matrix.ext fun i j => by
    have := congrFun (congrFun b (e3 g r (.inl i))) (e3 g r (.inr (.inr j)))
    rw [Matrix.smul_apply, q, block_apply_inl_inr_inr, block_apply_inl_inr_inr, smul_eq_mul] at this
    rw [Matrix.zero_apply]; linear_combination this
  exact ⟨S, smul_right_injective _ (two_ne_zero' ℂ) (b.trans (by simp [smul_block_matrix _ _ _ _ M]))⟩
end
theorem sigma_complex_coordinates (h : μ ∈ hermitianDomain2 D μ₀) : (e.σ μ).1 ∈ MixedShimura2.siegelBlockMatrices g r ∧ (e.σ μ).2 ∈ B.D.X ∧ hqMem3 ℂ e.α *ᵥ μ = -I • permutationTags (e.σ μ).2 ∧
    MixedShimura2.inducedMap (e.σ μ).1 = (2 * I) • complexRho e μ := by
  obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  exact ⟨a.1, a.2, by rw [b, smul_smul]; simp [hqMem3], c⟩
theorem sigma_period_block_condition (l : Siegel2.coefficientNorm2) (h : μ ∈ hermitianDomain2 D μ₀) : IsInfinitesimallySymplectic (local_rules (Siegel2.hcLe2 (MixedShimura2.tau2 (e.σ μ).1))) :=
  isInfinitesimallySymplectic_map ofRealHom ((l g).1 _ (sigma_complex_coordinates e h).1.2).2.1
theorem two_mul_I_ne_zero : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem graph_commutator_eq_scaled_ad (h : μ ∈ hermitianDomain2 D μ₀) (x : Vec2 n ℂ) :
    MixedShimura2.inducedMap (e.σ μ).1 * complexRho e x - complexRho e x * MixedShimura2.inducedMap (e.σ μ).1 = (2 * I) • complexRho e (ad D.L ℂ μ *ᵥ x) := by
  rw [(sigma_complex_coordinates e h).2.2.2, complex_rho_lie_bracket, smul_mul_assoc, mul_smul_comm, smul_sub]
def Y (T : CoordinateFamily (g + r)) : Vec2 n ℂ →ₗ[ℂ] CoordinateFamily (g + r) where
  toFun x := periodGraphQuotient T * complexRho e x * periodGraphInclusion T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem tangent_map_apply (T : CoordinateFamily (g + r)) (x : Vec2 n ℂ) : Y e T x = periodGraphQuotient T * complexRho e x * periodGraphInclusion T := rfl
section
variable (M : ComplexStructureEquivariance) (h : μ ∈ hermitianDomain2 D μ₀)
include M h
theorem graph_square_eq_neg_one : MixedShimura2.inducedMap (e.σ μ).1 * MixedShimura2.inducedMap (e.σ μ).1 = -1 := by
  have u := (M g r _ (sigma_complex_coordinates e h).1).1.isUnit
  have d : (fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) = -1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [smul_smul]
  rw [MixedShimura2.inducedMap, mul_assoc, mul_assoc (MixedShimura2.left_supplement_of_base _) _ (MixedShimura2.left_supplement_of_base _)⁻¹, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, ← mul_assoc (fromBlocks _ _ _ _), d,
    neg_mul, one_mul, mul_neg, mul_nonsing_inv _ u]
theorem graph_mul_period_columns : MixedShimura2.inducedMap (e.σ μ).1 * periodGraphInclusion (e.σ μ).1 = I • periodGraphInclusion (e.σ μ).1 := (((M g r _ (sigma_complex_coordinates e h).1).2.1 _).2 rfl).1
include e in
theorem split (x : Vec2 n ℂ) : ∃ x' z, ad D.L ℂ μ *ᵥ x' = -x' ∧ x = x' + (ad D.L ℂ μ + 1) *ᵥ z := by
  have c : ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x := by
    refine inj e ?_ ?_
    · have q := graph_square_eq_neg_one e M h
      rw [(sigma_complex_coordinates e h).2.2.2, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
        ← eq_inv_smul_iff₀ (by norm_num)] at q
      simp only [complex_rho_lie_bracket]
      generalize complexRho e μ = X at q ⊢
      generalize complexRho e x = Z
      calc _ = X * X * (X * Z) - 3 • (X * X * (Z * X)) + 3 • (X * Z * (X * X)) - Z * X * (X * X) := by noncomm_ring
        _ = _ := by simp only [q, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    · have q := ad_complex_cube (HasLocalProductExpansion.point2 (sigma_complex_coordinates e h).2.1)
      simp only [alpha_preserves_lie_bracket, (sigma_complex_coordinates e h).2.2.1, ad_smul, smul_mulVec, mulVec_smul, smul_smul]
      rw [mulVec_mulVec, mulVec_mulVec, ← pow_three' (ad _ _ _), q, neg_mulVec, smul_neg, ← neg_smul]
      congr 1; linear_combination I * I_mul_I
  refine ⟨(2 : ℂ)⁻¹ • (ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x - ad D.L ℂ μ *ᵥ x), x - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ x, ?_, ?_⟩ <;>
    simp only [mulVec_smul, mulVec_sub, add_mulVec, one_mulVec, c] <;> module
theorem tangent_map_kills_ad_add_one (z : Vec2 n ℂ) : Y e (e.σ μ).1 ((ad D.L ℂ μ + 1) *ᵥ z) = 0 := by
  have s : IsInfinitesimallySymplectic (MixedShimura2.inducedMap (e.σ μ).1) := by rw [(sigma_complex_coordinates e h).2.2.2, ← map_smul]; exact (complex_rho_and_low_eigenvectors e _).1
  have l := graph_quotient_mul_symplectic_lie (sigma_complex_coordinates e h).1.1 s
  rw [graph_mul_period_columns e M h, transpose_smul, Matrix.smul_mul, ← graph_quotient_eq_transpose_mul_J (sigma_complex_coordinates e h).1.1] at l
  refine (smul_eq_zero.1 ?_).resolve_left two_mul_I_ne_zero
  rw [add_mulVec, one_mulVec, map_add, smul_add, ← map_smul, tangent_map_apply, map_smul, ← graph_commutator_eq_scaled_ad e h, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ (MixedShimura2.inducedMap _), graph_mul_period_columns e M h, tangent_map_apply]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]; module
theorem rho_zero_of_tangent_kernel (a : ad D.L ℂ μ *ᵥ x = -x) (b : Y e (e.σ μ).1 x = 0) : complexRho e x = 0 := by
  have p := graph_commutator_eq_scaled_ad e h x
  have q := graph_square_eq_neg_one e M h
  have o := graph_mul_period_columns e M h
  have l := graph_quotient_mul_symplectic_lie (sigma_complex_coordinates e h).1.1 (complex_rho_and_low_eigenvectors e x).1
  rw [a, map_neg] at p
  rw [tangent_map_apply] at b
  generalize complexRho e x = Z at *
  generalize MixedShimura2.inducedMap (e.σ μ).1 = X at *
  have c : X * Z = -I • Z := by
    have : (2 * I) • (X * Z + Z * X) = 0 := by
      calc _ = -(X * ((2 * I) • -Z) + ((2 * I) • -Z) * X) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]; module
        _ = Z * (X * X) - X * X * Z := by rw [← p]; noncomm_ring
        _ = 0 := by rw [q]; noncomm_ring
    linear_combination (norm := module) (2 : ℂ)⁻¹ • p + (2 : ℂ)⁻¹ • (smul_eq_zero.1 this).resolve_left two_mul_I_ne_zero
  have k : ∀ u, periodGraphQuotient (e.σ μ).1 *ᵥ Z *ᵥ u = 0 → Z *ᵥ u = 0 := fun u => eq_zero_of_neg_eigenvector_and_ker o (by rw [mulVec_mulVec, c, smul_mulVec])
  have z : Z * periodGraphInclusion (e.σ μ).1 = 0 := matrix_ext_of_mul_vec fun u => by
    rw [← mulVec_mulVec, zero_mulVec]; exact k _ (by rw [mulVec_mulVec, mulVec_mulVec, b, zero_mulVec])
  exact matrix_ext_of_mul_vec fun u => (k u (by rw [mulVec_mulVec, l, z]; simp)).trans (zero_mulVec u).symm
include e in
theorem ad_period_on_grade_two (M' : LieBlockAlgebraStatement) (l : Siegel2.coefficientNorm2) (m : s ∈ G D ℂ 2) : ad D.L ℂ μ *ᵥ s = -s := by
  obtain ⟨S, q⟩ := complex_rho_grade_two_blocks e M' m
  refine inj e (smul_right_injective _ two_mul_I_ne_zero ((graph_commutator_eq_scaled_ad e h s).symm.trans ?_)) (by rw [alpha_preserves_lie_bracket, mulVec_neg, alpha_vanishes_on_positive_grade e m]; simp)
  rw [(M g r _ (sigma_complex_coordinates e h).1).2.2.1, q, ((M' g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (sigma_period_block_condition e l h) exists_representation_and_projection]
  beta_reduce
  rw [map_neg, q, smul_neg, ← neg_smul, smul_block_matrix _ _ _ _ M']
  simp [scaledBoxBudget]
end
section
variable {frameMatrix3 : PureShimura2.Frame2 B.D.L B.D.y₀} (h : μ ∈ hermitianDomain2 D μ₀) (f : PureShimura2.IsAdaptedFrame2 B.D.L B.D.y₀ (e.σ μ).2 frameMatrix3)
include h f
theorem killing_frame_annihilates_ad_add_one : (of frameMatrix3)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α * (ad D.L ℂ μ + 1) = 0 := by
  have a := congrArg (fun Z => Zᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α) f.2.1
  simp only [← ad_complexify, transpose_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_assoc (of frameMatrix3)ᵀ, ad_transpose_killing, Matrix.neg_mul,
    Matrix.mul_neg, neg_eq_iff_eq_neg] at a
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc _ _ (ad D.L ℂ μ), alpha_intertwines_ad, (sigma_complex_coordinates e h).2.2.1, ad_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (killingMatrix2 _ _), a, Matrix.mul_assoc, smul_neg, smul_smul]
  simp
theorem alpha_zero_of_killing_frame_kernel (hc : Lie.Comparison2) (a : ad D.L ℂ μ *ᵥ x = -x) (b : ((of frameMatrix3)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α) *ᵥ x = 0) : hqMem3 ℂ e.α *ᵥ x = 0 := by
  have p := HasLocalProductExpansion.projector_eq_gram_formula (HasLocalProductExpansion.complex_dimension_sl_two hc f.1) (HasLocalProductExpansion.point2 f.1) f.2.1 f.2.2
  have c := alpha_preserves_lie_bracket e μ x
  rw [a, mulVec_neg, (sigma_complex_coordinates e h).2.2.1, ad_smul, neg_smul, neg_mulVec, neg_inj, smul_mulVec] at c
  rw [← mulVec_mulVec] at b
  generalize hqMem3 ℂ e.α *ᵥ x = z at *
  have d : ad B.D.L ℂ (permutationTags (e.σ μ).2) *ᵥ z = -I • z := by
    conv_rhs => rw [c, smul_smul]
    simp
  have q : ((B.D.bracket2 (e.σ μ).2)ᵀ * killingMatrix2 B.D.L ℂ) *ᵥ z = 0 := by
    rw [p, transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec, b, mulVec_zero]
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero B.D.mem) (Eq.trans ?_ q)
  simp only [Datum2.bracket2, Datum2.complexAdjoint, transpose_neg, transpose_smul, transpose_add, pow_two, transpose_mul, neg_mul, smul_mul_assoc, add_mul,
    mul_assoc, ad_transpose_killing, mul_neg]
  rw [← mul_assoc _ᵀ, ad_transpose_killing]
  simp only [neg_mul, neg_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_smul, neg_neg, smul_neg, smul_smul]
  simp only [mul_neg, I_mul_I, neg_neg]; module
end
section
variable {R : Type} [Field R] [CharZero R] {s s' : Vec2 n R}
theorem ad_mem_grade_two (h : s ∈ G D R 2) (v : Vec2 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← exists_scaled_trace_projection (D := D) v, mulVec_add, mulVec_add, ad_grade_two_one_eq_zero h (proj_one_mul_vec_mem_grade_one v), ad_grade_two_two_eq_zero h (rho_inv_mul_rho v), add_zero, add_zero]; simpa only [add_zero] using ad_mem_grade_add h (proj_zero_mul_vec_mem_grade_zero v)
theorem ad_mul_ad_eq_zero_of_grade_two (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, ad_grade_two_two_eq_zero h (ad_mem_grade_two h' v), zero_mulVec]
theorem one_add_ad_preserves_bracket (h : s ∈ G D R 2) : harm D.L (1 + ad D.L R s) ∧ (1 + ad D.L R s) * (1 + ad D.L R (-s)) = 1 := ⟨fun x => by
    rw [add_mulVec, one_mulVec, ad_add, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), ad_mul_ad_eq_zero_of_grade_two (ad_mem_grade_two h x) h, ad_bracket_eq_commutator]
    noncomm_ring, by
  rw [add_mul, mul_add (ad D.L R s), ad_mul_ad_eq_zero_of_grade_two h (neg_mem h), ad_neg]; noncomm_ring⟩
end
theorem eq_re_add_I_smul_im (x : Vec2 n ℂ) : x = permutationTags (re ∘ x) + I • permutationTags (im ∘ x) := funext fun i => by simp [permutationTags, mul_comm I]
theorem ofReal_matrix_mul {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (A' : Matrix b c ℝ) : (A * A').map ofReal = A.map ofReal * A'.map ofReal :=
  Matrix.map_mul (f := ofRealHom)
theorem complexification_of_aut {a : SquareMatrix n ℝ} (h : IsAut2 D μ₀ a) : harm D.L (a.map ofReal) ∧ a.map ofReal * a⁻¹.map ofReal = 1 := ⟨fun x => by
    have e : ∀ u, a.map ofReal * ad D.L ℂ (permutationTags u) = ad D.L ℂ (a.map ofReal *ᵥ permutationTags u) * a.map ofReal := fun u => by
      rw [← complexify_mulVec2, ad_complexify, ad_complexify, ← ofReal_matrix_mul, ← ofReal_matrix_mul, h.2.1]
    rw [eq_re_add_I_smul_im x]
    simp only [mulVec_add, mulVec_smul, ad_add, ad_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, e], by
  rw [← ofReal_matrix_mul, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
theorem rank_ad_add_one_invariant {c c' : SquareMatrix n ℂ} (h : harm D.L c ∧ c * c' = 1) : (ad D.L ℂ (c *ᵥ μ) + 1).rank = (ad D.L ℂ μ + 1).rank := by
  rw [← rank_mul_eq_right_of_isUnit_det c (ad D.L ℂ μ + 1) (isUnit_det_of_right_inverse h.2),
    ← rank_mul_eq_left_of_isUnit_det c' (c * _) (isUnit_det_of_left_inverse h.2), h.1.ad_mulVec_eq_conj h.2, mul_add, add_mul, mul_one, h.2]
theorem growthRate (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D) (h : μ ∈ hermitianDomain2 D μ₀) : (ad D.L ℂ μ + 1).rank + complexDimension2 D μ₀ = n := by
  obtain ⟨a, s, p, q, rfl⟩ := ((idealUnit n D μ₀ h₀).2.1 μ h).2.1
  rw [← mulVec_mulVec, rank_ad_add_one_invariant (complexification_of_aut p), rank_ad_add_one_invariant (one_add_ad_preserves_bracket q), complexDimension2, Nat.add_sub_cancel' (rank_le_width _)]
theorem frame_kernel_iff_mem_ad_range (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D) {F : Frame2 D μ₀} (f : IsAdaptedFrame2 D μ₀ μ F) :
    (of F)ᵀ *ᵥ x = 0 ↔ ∃ z, (ad D.L ℂ μ + 1) *ᵥ z = x := by
  have : LinearMap.range (ad D.L ℂ μ + 1).mulVecLin = LinearMap.ker (of F)ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have := congrArg transpose f.2.1
      rw [transpose_mul, transpose_transpose, transpose_neg] at this
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_add, this, Matrix.mul_one,
        neg_add_cancel, zero_mulVec]
    · have a := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
      have b := growthRate idealUnit h₀ f.1
      have c := (rank_transpose (of F)).trans f.2.2
      rw [Module.finrank_fin_fun] at a
      unfold rank at b c
      omega
  exact (SetLike.ext_iff.1 this x).symm
theorem transport_frame_by_inverse_transpose {c c' : SquareMatrix n ℂ} (h : harm D.L c ∧ c * c' = 1) {F : Frame2 D μ₀} (f : IsAdaptedFrame2 D μ₀ μ F) (m : c *ᵥ μ ∈ hermitianDomain2 D μ₀) :
    IsAdaptedFrame2 D μ₀ (c *ᵥ μ) (c'ᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact isUnit_det_of_left_inverse h.2)).trans f.2.2⟩
  change _ * (c'ᵀ * of F) = -(c'ᵀ * of F)
  rw [h.1.ad_mulVec_eq_conj h.2, ← Matrix.mul_assoc, ← transpose_mul, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h.2, one_mul, transpose_mul,
    Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
end MixedShimura3.PeriodFrames
