/- Reading edition
Develops projector lifts P M P + (1 − P), a Killing adjoint involution, and determinant
identities giving a positive Gram factor with a cocycle relation under integral
automorphisms.
-/

import P.PureShimura.A.AutomorphicFormGrowthInputs
import P.PureShimura.P.PeriodDomainChartSpecifications
import P.SpecialSubvarieties.B.BoundedFramesAndComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.P
open Matrix Complex HermitianTransfer.B HermitianTransfer.FrameCompactness
open PureShimura2.N (isAutomorphismMatrix movesTo BoundedFrobeniusPrime domainAutomorphismProperties)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P Q M N A W g g' : Matrix κ κ ℂ}
theorem mul_mul_of_mul_eq (h : A * P = Q) (X : Matrix κ κ ℂ) : A * (P * X) = Q * X := by rw [← mul_assoc, h]
def liftToGenericFiber (P M : Matrix κ κ ℂ) : Matrix κ κ ℂ := P * M * P + (1 - P)
theorem lift_mul_of_idempotent (h : P * P = P) (M N : Matrix κ κ ℂ) : liftToGenericFiber P (M * P * N) = liftToGenericFiber P M * liftToGenericFiber P N := by
  simp only [liftToGenericFiber, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h, mul_mul_of_mul_eq h, mul_one, one_mul]
  abel
theorem liftToGenericFiber_congr (h : P * M * P = P * N * P) : liftToGenericFiber P M = liftToGenericFiber P N := by rw [liftToGenericFiber, h, liftToGenericFiber]
theorem liftToGenericFiber_eq_one (h : P * M * P = P) : liftToGenericFiber P M = 1 := by rw [liftToGenericFiber, h, add_sub_cancel]
theorem map_filter_compl (h : A ^ 3 = -A) (e : A * W = (2 * I) • W ∨ W * A = (2 * I) • W) : W = 0 := by
  have : (2 * I) • (2 * I) • (2 * I) • W = -((2 * I) • W) := by
    rcases e with e | e
    · simpa only [pow_three, mul_assoc, e, Matrix.mul_smul, neg_mul] using congrArg (· * W) h
    · simpa only [pow_three, ← mul_assoc, e, Matrix.smul_mul, mul_neg] using congrArg (W * ·) h
  rw [smul_smul, smul_smul, eq_neg_iff_add_eq_zero, ← add_smul,
    show 2 * I * (2 * I) * (2 * I) + 2 * I = -6 * I by linear_combination 8 * I * I_mul_I] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
structure SingleStepContraction (P Q g : Matrix κ κ ℂ) : Prop where
  u : IsUnit g.det
  p : P * P = P
  q : Q * Q = Q
  a : Q * (g * P) = g * P
  b : P * (g⁻¹ * Q) = g⁻¹ * Q
theorem SingleStepContraction.det (h : SingleStepContraction P Q g) (e : P * g' * Q = P * g') (M : Matrix κ κ ℂ) :
    (liftToGenericFiber P (g' * M * g)).det = (liftToGenericFiber P (g' * g)).det * (liftToGenericFiber Q M).det := by
  have i := mul_nonsing_inv_cancel_left _ Q h.u
  have e1 : liftToGenericFiber P (g⁻¹ * Q * M * g) = 1 + g⁻¹ * Q * (Q * (M - 1) * (g * P)) := by
    simp only [liftToGenericFiber, mul_sub, sub_mul, ← mul_assoc, mul_one]
    rw [mul_assoc P g⁻¹, h.b, mul_assoc g⁻¹ Q Q, h.q, mul_assoc (g⁻¹ * Q) g P, mul_assoc g⁻¹ Q (g * P), h.a,
      nonsing_inv_mul_cancel_left _ _ h.u]
    abel
  have e2 : liftToGenericFiber Q M = 1 + Q * (M - 1) * (g * P) * (g⁻¹ * Q) := by
    rw [mul_assoc, mul_assoc g, h.b, i, liftToGenericFiber, mul_sub, sub_mul, mul_one, h.q]
    abel
  rw [e2, det_one_add_mul_comm, ← e1, ← det_mul, ← lift_mul_of_idempotent h.p]
  refine congrArg _ (liftToGenericFiber_congr ?_)
  rw [← mul_assoc (g' * g * P), ← mul_assoc (g' * g * P), mul_assoc (g' * g), h.b, mul_assoc g' g, i]
  simp only [← mul_assoc, e]
theorem SingleStepContraction.inv2 (h : SingleStepContraction P Q g) (e : P * g' * Q = P * g') : liftToGenericFiber P (g' * g) * (g⁻¹ * Q) = P * g' := by
  rw [liftToGenericFiber, add_mul, sub_mul, mul_assoc, h.b, one_mul, sub_self, add_zero, mul_assoc, mul_assoc,
    mul_nonsing_inv_cancel_left _ Q h.u, ← mul_assoc, e]
theorem SingleStepContraction.adjoin_eq_ev (h : SingleStepContraction P Q g) (e : P * g' * Q = P * g') :
    (liftToGenericFiber P (g' * g)).det • Q = g * (adjugate (liftToGenericFiber P (g' * g)) * (P * g')) := by
  have := h.inv2 e
  generalize liftToGenericFiber P (g' * g) = G at this ⊢
  rw [← this, ← mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ Q h.u]
end

variable {D : Datum2} {x y y' : Vec2 D.n ℝ} {g g' : SquareMatrix D.n ℂ}

theorem ad_ofReal_eq_map (y : Vec2 D.n ℝ) : D.complexAdjoint y = hMem8 (ad D.L ℝ y) := by
  ext p q; simp [Datum2.complexAdjoint, permutationTags, ad, Matrix.sum_apply]
theorem digitCombo_eq_baseChange (y : Vec2 D.n ℝ) : D.bracket2 y = prob (D.complexAdjoint y) := by rw [Datum2.bracket2, prob, sq]; module
theorem point2 (h : y ∈ D.X) : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
theorem base_point_mem_domain : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem finalCost (h : y ∈ D.X) : D.complexAdjoint y ^ 3 = -D.complexAdjoint y := by rw [ad_ofReal_eq_map]; exact ResidueVector (point2 h)
theorem complexAdjoint_mul_projector (h : y ∈ D.X) : D.complexAdjoint y * D.bracket2 y = I • D.bracket2 y := by rw [digitCombo_eq_baseChange]; exact mul_projector_eq_I_smul (finalCost h)
theorem projector_mul_complexAdjoint (h : y ∈ D.X) : D.bracket2 y * D.complexAdjoint y = I • D.bracket2 y := by
  rw [← complexAdjoint_mul_projector h, digitCombo_eq_baseChange, prob]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
theorem projector_mul_of_eigen {W : SquareMatrix D.n ℂ} (e : D.complexAdjoint y * W = I • W) : D.bracket2 y * W = W := by rw [digitCombo_eq_baseChange]; exact mul_eq_self2 e
theorem digitCombo_idempotent (h : y ∈ D.X) : D.bracket2 y * D.bracket2 y = D.bracket2 y := projector_mul_of_eigen (complexAdjoint_mul_projector h)
theorem exists_fourth_roots (h : y ∈ D.X) {w : Vec2 D.n ℂ} (e : D.complexAdjoint y *ᵥ w = I • w) : ad D.L ℂ w * D.bracket2 y = 0 := map_filter_compl (finalCost h) (Or.inl (by
  have := ad_bracket_eq_commutator (L := D.L) (permutationTags y) w
  rw [← Datum2.complexAdjoint, e, ad_eq_ad_linear, map_smul, ← ad_eq_ad_linear] at this
  rw [← mul_assoc, eq_add_of_sub_eq this.symm, add_mul, mul_assoc, complexAdjoint_mul_projector h, Matrix.mul_smul, Matrix.smul_mul]
  module))
theorem hDistLe6 (h : y ∈ D.X) {w : Vec2 D.n ℂ} (e : D.pm y *ᵥ w = w) : D.bracket2 y * D.e2 w = D.bracket2 y := by
  have c := finalCost h
  rw [pow_three] at c
  have a : D.complexAdjoint y * D.pm y = -I • D.pm y := by
    simp only [Datum2.pm, sq, Matrix.mul_smul, mul_sub, c]
    match_scalars
    · ring
    · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  have := ad_bracket_eq_commutator (L := D.L) (permutationTags y) w
  rw [← Datum2.complexAdjoint, show D.complexAdjoint y *ᵥ w = -I • w by rw [← e, mulVec_mulVec, a, smul_mulVec], ad_eq_ad_linear, map_smul, ← ad_eq_ad_linear] at this
  have z : D.bracket2 y * ad D.L ℂ w = 0 := map_filter_compl (finalCost h) (Or.inr (by
    rw [mul_assoc, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this), mul_sub, ← mul_assoc, projector_mul_complexAdjoint h, Matrix.mul_smul,
      Matrix.smul_mul]
    module))
  rw [Datum2.e2, mul_add, mul_add, mul_one, sq, Matrix.mul_smul, ← mul_assoc, z, zero_mul, smul_zero, add_zero, add_zero]

theorem modularAction (hx : x ∈ D.X) (a : isAutomorphismMatrix D g) (t : movesTo D g x y) : SingleStepContraction (D.bracket2 x) (D.bracket2 y) g := by
  obtain ⟨hy, e⟩ := t
  have s : D.complexAdjoint y = ad D.L ℂ (permutationTags y - g *ᵥ permutationTags x) + ad D.L ℂ (g *ᵥ permutationTags x) := by
    rw [ad_eq_ad_linear, ad_eq_ad_linear, ← map_add, sub_add_cancel]; rfl
  generalize permutationTags y - g *ᵥ permutationTags x = w at e s
  have z := exists_fourth_roots hy (w := w) (by rw [← e, mulVec_mulVec, complexAdjoint_mul_projector hy, smul_mulVec])
  have b : D.complexAdjoint x * (g⁻¹ * D.bracket2 y) = I • (g⁻¹ * D.bracket2 y) := by
    rw [← Matrix.mul_smul, ← complexAdjoint_mul_projector hy, s, add_mul, z, zero_add, ← nonsing_inv_mul_cancel_left g (D.complexAdjoint x * _) a.1,
      ← mul_assoc g, Datum2.complexAdjoint, a.2, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1]
  have z' := exists_fourth_roots hx (w := g⁻¹ *ᵥ w) (by rw [← e, mulVec_mulVec w g⁻¹, mulVec_mulVec, b, smul_mulVec])
  have c := a.2 (g⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at c
  refine ⟨a.1, digitCombo_idempotent hx, digitCombo_idempotent hy, projector_mul_of_eigen ?_, projector_mul_of_eigen b⟩
  rw [← mul_assoc, s, add_mul, ← c, ← a.2, add_mul, mul_assoc, z', mul_zero, zero_add, mul_assoc, ← Datum2.complexAdjoint, complexAdjoint_mul_projector hx,
    Matrix.mul_smul]

variable (D) in
def degree4 (M : SquareMatrix D.n ℂ) : SquareMatrix D.n ℂ := (killingMatrix2 D.L ℂ)⁻¹ * (Mᴴ * killingMatrix2 D.L ℂ)
theorem isUnit_killingMatrix_det : IsUnit (killingMatrix2 D.L ℂ).det := (killing_det_ne_zero D.mem).isUnit
theorem degree_mul4 (M N : SquareMatrix D.n ℂ) : degree4 D (M * N) = degree4 D N * degree4 D M := by
  simp only [degree4, conjTranspose_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ isUnit_killingMatrix_det]
theorem degree_add (M N : SquareMatrix D.n ℂ) : degree4 D (M + N) = degree4 D M + degree4 D N := by simp only [degree4, conjTranspose_add, mul_add, add_mul]
theorem degree_smul2 (c : ℂ) (M : SquareMatrix D.n ℂ) : degree4 D (c • M) = star c • degree4 D M := by
  simp only [degree4, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem degree_neg3 (M : SquareMatrix D.n ℂ) : degree4 D (-M) = -degree4 D M := by simp only [degree4, conjTranspose_neg, mul_neg, neg_mul]
theorem degree_basis : degree4 D 1 = 1 := by rw [degree4, conjTranspose_one, one_mul, nonsing_inv_mul _ isUnit_killingMatrix_det]
theorem norm_det_degree (M : SquareMatrix D.n ℂ) : ‖(degree4 D M).det‖ = ‖M.det‖ := by
  rw [degree4, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ isUnit_killingMatrix_det, mul_one, det_conjTranspose, norm_star]
theorem degree_ad (Z : Vec2 D.n ℂ) : degree4 D (ad D.L ℂ Z) = ad D.L ℂ (-star Z) := by
  have e : (ad D.L ℂ Z)ᴴ = (ad D.L ℂ (star Z))ᵀ := by ext p q; simp [ad, Matrix.sum_apply]
  rw [degree4, e, eq_neg_of_add_eq_zero_left (ad_skew_killing (L := D.L) (star Z)), mul_neg, nonsing_inv_mul_cancel_left _ _ isUnit_killingMatrix_det, ad_eq_ad_linear, ad_eq_ad_linear, map_neg]
theorem star_complexify (y : Vec2 D.n ℝ) : star (permutationTags y) = permutationTags y := funext fun _ => conj_ofReal _
theorem degree_projector (y : Vec2 D.n ℝ) : degree4 D (D.bracket2 y) = D.bracket2 y := by
  have e : degree4 D (D.complexAdjoint y) = -D.complexAdjoint y := by rw [Datum2.complexAdjoint, degree_ad, star_complexify, ad_eq_ad_linear, map_neg, ad_eq_ad_linear]
  simp [Datum2.bracket2, sq, degree_neg3, degree_smul2, degree_add, degree_mul4, e]
theorem degree_e2 (Z : Vec2 D.n ℂ) : degree4 D (D.e2 Z) = D.e2 (-star Z) := by
  simp only [Datum2.e2, sq, degree_add, degree_smul2, degree_mul4, degree_basis, degree_ad, star_inv₀, star_ofNat]
theorem norm_det_lift_degree (y : Vec2 D.n ℝ) (M : SquareMatrix D.n ℂ) : ‖(liftToGenericFiber (D.bracket2 y) (degree4 D M)).det‖ = ‖(liftToGenericFiber (D.bracket2 y) M).det‖ := by
  rw [← norm_det_degree (liftToGenericFiber _ M)]
  simp only [liftToGenericFiber, sub_eq_add_neg, degree_add, degree_mul4, degree_neg3, degree_basis, degree_projector, mul_assoc]
theorem SingleStepContraction.degree4 (h : SingleStepContraction (D.bracket2 x) (D.bracket2 y) g) : D.bracket2 x * degree4 D g * D.bracket2 y = D.bracket2 x * degree4 D g := by
  simpa only [degree_mul4, degree_projector] using congrArg (P.degree4 D) h.a

variable (D) in
abbrev E (y : Vec2 D.n ℝ) : SquareMatrix D.n ℂ := D.e2 (D.co D.y₀ y)
theorem matrixPointMap_eq_det_lift (g : SquareMatrix D.n ℂ) (y : Vec2 D.n ℝ) : D.idx5 g y = (liftToGenericFiber (D.bracket2 D.y₀) (g * E D y)).det := by
  rw [liftToGenericFiber, ← mul_assoc]; rfl
theorem blockMinGram_eq (y : Vec2 D.n ℝ) : blockMinGram D y = ‖(liftToGenericFiber (D.bracket2 D.y₀) (degree4 D (E D y) * E D y)).det‖ := by
  rw [← matrixPointMap_eq_det_lift, degree_e2]; rfl
theorem integral_automorph_props {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) : isAutomorphismMatrix D (domainActionMatrix D γ) ∧ degree4 D (domainActionMatrix D γ) * domainActionMatrix D γ = 1 ∧
    ∀ y ∈ D.X, movesTo D (domainActionMatrix D γ) y (act2 γ y) := by
  refine ⟨⟨isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1, cast_matrix_intertwines_ad h⟩, ?_, fun y hy => ⟨h.2.subset ⟨y, hy, rfl⟩, ?_⟩⟩
  · rw [degree4, show (domainActionMatrix D γ)ᴴ = (hgZero2 ℂ γ)ᵀ from Matrix.ext fun _ _ => star_intCast _, mul_assoc]
    exact (congrArg _ (cast_matrix_preserves_killing h)).trans (nonsing_inv_mul _ isUnit_killingMatrix_det)
  · rw [show permutationTags (act2 γ y) = domainActionMatrix D γ *ᵥ permutationTags y from funext fun i => by simp [permutationTags, act2, domainActionMatrix, mulVec, dotProduct], sub_self,
      mulVec_zero]

variable (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties)
include ch idealUnit
theorem chart2 (hy : y ∈ D.X) : isAutomorphismMatrix D (E D y) ∧ movesTo D (E D y) D.y₀ y ∧ D.bracket2 D.y₀ * E D y = D.bracket2 D.y₀ :=
  have h := ((ch D).1 _ base_point_mem_domain).2 y hy
  ⟨(idealUnit D).1 _ (((idealUnit D).2.2 _ base_point_mem_domain).2.1 _ h.1), h.2.1, hDistLe6 base_point_mem_domain h.1⟩
theorem chart_single_step_contraction (hy : y ∈ D.X) : SingleStepContraction (D.bracket2 D.y₀) (D.bracket2 y) (E D y) := modularAction base_point_mem_domain (chart2 ch idealUnit hy).1 (chart2 ch idealUnit hy).2.1
theorem projection_mul_identity (hy : y ∈ D.X) : D.bracket2 D.y₀ * D.bracket2 y = (E D y)⁻¹ * D.bracket2 y := by
  rw [← (chart_single_step_contraction ch idealUnit hy).b, ← mul_mul_of_mul_eq (chart2 ch idealUnit hy).2.2 (_ * _), mul_nonsing_inv_cancel_left _ _ (chart_single_step_contraction ch idealUnit hy).u]
theorem factor_through_of_kernel (hy : y ∈ D.X) (a : isAutomorphismMatrix D g) (t : movesTo D g y y') :
    g * E D y * D.bracket2 D.y₀ = E D y' * D.bracket2 D.y₀ * (g * E D y) * D.bracket2 D.y₀ := by
  have e : D.bracket2 y' * (g * E D y * D.bracket2 D.y₀) = g * E D y * D.bracket2 D.y₀ := by
    rw [mul_assoc, ← (chart_single_step_contraction ch idealUnit hy).a, ← mul_assoc g, mul_mul_of_mul_eq (modularAction hy a t).a]
  rw [mul_assoc _ (g * E D y), ← e, ← mul_assoc (_ * D.bracket2 D.y₀), mul_assoc (E D y'), projection_mul_identity ch idealUnit t.1,
    mul_nonsing_inv_cancel_left _ _ (chart_single_step_contraction ch idealUnit t.1).u]
theorem automorphyFactor_mul2 (hy : y ∈ D.X) (a : isAutomorphismMatrix D g) (t : movesTo D g y y') (g' : SquareMatrix D.n ℂ) :
    D.idx5 (g' * g) y = D.idx5 g' y' * D.idx5 g y := by
  rw [matrixPointMap_eq_det_lift, matrixPointMap_eq_det_lift, matrixPointMap_eq_det_lift, ← det_mul, ← lift_mul_of_idempotent (digitCombo_idempotent base_point_mem_domain)]
  refine congrArg _ (liftToGenericFiber_congr ?_)
  simpa only [mul_assoc] using congrArg (D.bracket2 D.y₀ * g' * ·) (factor_through_of_kernel ch idealUnit hy a t)
theorem norm_matrixPointMap_degree_mul (hy : y ∈ D.X) (a : isAutomorphismMatrix D g) (t : movesTo D g y y') :
    ‖D.idx5 (degree4 D (E D y) * degree4 D g * g) y‖ = blockMinGram D y' * ‖D.idx5 g y‖ ^ 2 := by
  have e := congrArg (degree4 D) (factor_through_of_kernel ch idealUnit hy a t)
  rw [degree_mul4 _ (D.bracket2 _), degree_mul4 _ (D.bracket2 _), degree_mul4 (_ * D.bracket2 _), degree_mul4 _ (D.bracket2 _), degree_projector] at e
  rw [automorphyFactor_mul2 ch idealUnit hy a t, norm_mul, sq, ← mul_assoc, blockMinGram_eq, matrixPointMap_eq_det_lift g y, matrixPointMap_eq_det_lift, ← degree_mul4]
  congr 1
  rw [← norm_det_lift_degree _ (g * E D y), mul_comm, ← norm_mul, ← det_mul, ← lift_mul_of_idempotent (digitCombo_idempotent base_point_mem_domain)]
  refine congrArg _ (congrArg _ (liftToGenericFiber_congr ?_))
  simpa only [mul_assoc] using congrArg (· * E D y' * D.bracket2 D.y₀) e
theorem blockMinGram_mul_det_lift_eq_one (hy : y ∈ D.X) : blockMinGram D y * ‖(liftToGenericFiber (D.bracket2 D.y₀) (D.bracket2 y)).det‖ = 1 := by
  have e := congrArg (degree4 D) (chart2 ch idealUnit hy).2.2
  have i := (chart_single_step_contraction ch idealUnit hy).inv2 (chart_single_step_contraction ch idealUnit hy).degree4
  rw [degree_mul4, degree_projector] at e
  rw [← projection_mul_identity ch idealUnit hy, liftToGenericFiber, add_mul, sub_mul, mul_mul_of_mul_eq (digitCombo_idempotent base_point_mem_domain), one_mul, sub_self, add_zero, mul_assoc, mul_mul_of_mul_eq (digitCombo_idempotent base_point_mem_domain)] at i
  rw [blockMinGram_eq, ← norm_mul, ← det_mul, ← lift_mul_of_idempotent (digitCombo_idempotent base_point_mem_domain), liftToGenericFiber_eq_one, det_one, norm_one]
  rw [mul_assoc (_ * E D y), ← mul_assoc (D.bracket2 _), i, mul_assoc, e, digitCombo_idempotent base_point_mem_domain]
theorem blockMinGram_pos2 (hy : y ∈ D.X) : 0 < blockMinGram D y :=
  (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul ((blockMinGram_mul_det_lift_eq_one ch idealUnit hy).trans_ne one_ne_zero))
theorem blockMinGram_cocycle {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) (hy : y ∈ D.X) :
    blockMinGram D (act2 γ y) * ‖D.idx5 (domainActionMatrix D γ) y‖ ^ 2 = blockMinGram D y := by
  rw [← norm_matrixPointMap_degree_mul ch idealUnit hy (integral_automorph_props h).1 ((integral_automorph_props h).2.2 y hy), mul_assoc, (integral_automorph_props h).2.1, mul_one, matrixPointMap_eq_det_lift, blockMinGram_eq]

end PureShimura2.EntrywiseAnalyticAt.P
