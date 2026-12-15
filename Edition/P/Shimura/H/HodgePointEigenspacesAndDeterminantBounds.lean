/- Reading edition
Defines a complex Hodge-type point from a real vector and studies eigenvectors of its
adjoint action on graded pieces, proving sign constraints on an imaginary pairing and a
lower bound 1 ≤ ‖det‖.
-/

import P.Shimura.F.FrameActionAndModularFormSpaces
import P.Shimura.S.SiegelCoordinateEmbeddingOfPeriodDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.productCoeff
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S Set Filter Topology
open MixedShimura2 (hIdem4 local_rules)
variable {n : ℕ} {D : ActionCompatibilityData n} {J χ : Vec2 n ℝ} {x y z s : Vec2 n ℂ} {a b : SquareMatrix n ℝ} {k : ℕ}

def hodgePoint (D : ActionCompatibilityData n) (J : Vec2 n ℝ) : Vec2 n ℂ := -I • permutationTags J - (2 : ℂ)⁻¹ • splitting_map ℂ D.w
def IsGradeOneNegEigenvector (D : ActionCompatibilityData n) (J : Vec2 n ℝ) (x : Vec2 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (hodgePoint D J) *ᵥ x = -x
def Vbase (D : ActionCompatibilityData n) (J : Vec2 n ℝ) (x : Vec2 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (hodgePoint D J) *ᵥ x = 0
def imaginaryBracketPairing (D : ActionCompatibilityData n) (χ : Vec2 n ℝ) (x : Vec2 n ℂ) : ℝ := (permutationTags χ ⬝ᵥ ad D.L ℂ x *ᵥ star x).im
structure IsIntegralAutomorph (D : ActionCompatibilityData n) (a : SquareMatrix n ℝ) : Prop where
  hm : harm D.L a
  fix : ∀ s ∈ G D ℂ 2, local_rules a *ᵥ s = s
  w : jNumeratorPoly2 D ℂ *ᵥ local_rules a *ᵥ splitting_map ℂ D.w = splitting_map ℂ D.w
theorem ad_mem_grade_of_grade_zero {R : Type} [Field R] [CharZero R] {x y : Vec2 n R} (h : x ∈ G D R 0) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R k := by
  simpa using ad_mem_grade_add h h'
theorem ad_grade_one_mem_grade_two (h : x ∈ G D ℂ 1) (h' : y ∈ G D ℂ 1) : ad D.L ℂ x *ᵥ y ∈ G D ℂ 2 := ad_mem_grade_add (j := 1) (k := 1) h h'
theorem star_realCast_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Vec2 n ℂ) : star (local_rules A *ᵥ x) = local_rules A *ᵥ star x :=
  funext fun i => by simp [local_rules, mulVec, dotProduct]
theorem star_ad_mulVec2 (x y : Vec2 n ℂ) : star (ad D.L ℂ x *ᵥ y) = ad D.L ℂ (star x) *ᵥ star y :=
  funext fun i => by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem star_complexify2 (v : Vec2 n ℝ) : star (permutationTags v) = permutationTags v := funext fun _ => conj_ofReal _
theorem star_mem_grade (h : x ∈ G D ℂ k) : star x ∈ G D ℂ k := map_mem_grade (starRingEnd ℂ) h
theorem cast_projections_real_complex : local_rules (jNumeratorPoly2 D ℝ) = jNumeratorPoly2 D ℂ ∧ local_rules (hMulBound6 D ℝ) = hMulBound6 D ℂ ∧ local_rules (BinaryPolynomial2 D ℝ) = BinaryPolynomial2 D ℂ := ⟨map_projZero ofRealHom, map_projOne ofRealHom, map_projTwo ofRealHom⟩
theorem complexify_realCast_weight : permutationTags (splitting_map ℝ D.w) = splitting_map ℂ D.w := ringHom_comp_ratCastVec ofRealHom _
theorem ad_of_real_mul_vec (u v : Vec2 n ℝ) : ad D.L ℂ (permutationTags u) *ᵥ permutationTags v = permutationTags (ad D.L ℝ u *ᵥ v) := by rw [ad_complexify, complexify_mulVec2]
theorem exists_real_imaginary_decomposition (h : x ∈ G D ℂ k) : ∃ p ∈ G D ℝ k, ∃ q ∈ G D ℝ k, x = permutationTags p + I • permutationTags q := by
  have := mem_grade_iff2.1 h
  rw [← mapMatrix_grading ofRealHom] at this
  exact ⟨_, funext fun i => by simpa [W, mulVec, dotProduct, -ad_map_ringHom] using congrArg re (congrFun this i), _,
    funext fun i => by simpa [W, mulVec, dotProduct, -ad_map_ringHom] using congrArg im (congrFun this i), eq_re_add_I_im x⟩
theorem ad_hodgePoint_mulVec (u : x ∈ G D ℂ k) : ad D.L ℂ (hodgePoint D J) *ᵥ x = -I • ad D.L ℂ (permutationTags J) *ᵥ x - ((2 : ℂ)⁻¹ * k) • x := by
  rw [hodgePoint, ad_sub, ad_smul, ad_smul, sub_mulVec, smul_mulVec, smul_mulVec, ← W, mem_grade_iff2.1 u, smul_smul]
theorem star_hodgePoint : star (hodgePoint D J) = -splitting_map ℂ D.w - hodgePoint D J := funext fun i => by simp [hodgePoint, permutationTags, splitting_map]; ring
theorem IsGradeOneNegEigenvector.intStep (u : IsGradeOneNegEigenvector D J x) : Vbase D J (star x) := ⟨star_mem_grade u.1, by
  have := congrArg star u.2
  rw [star_ad_mulVec2, star_hodgePoint, ad_sub, ad_neg, sub_mulVec, neg_mulVec, ← W, mem_grade_iff2.1 (star_mem_grade u.1), star_neg] at this
  simpa using this⟩
theorem Vbase.intStep (u : Vbase D J x) : IsGradeOneNegEigenvector D J (star x) := ⟨star_mem_grade u.1, by
  have := congrArg star u.2
  rw [star_ad_mulVec2, star_hodgePoint, ad_sub, ad_neg, sub_mulVec, neg_mulVec, ← W, mem_grade_iff2.1 (star_mem_grade u.1), star_zero, sub_eq_zero] at this
  simpa using this.symm⟩
theorem first_joint_of_inputs {c : ℂ} (h : ∀ s ∈ G D ℂ 2, ad D.L ℂ y *ᵥ s = -s) (u : x ∈ G D ℂ 1) (v : z ∈ G D ℂ 1) (e : ad D.L ℂ y *ᵥ x = c • x)
    (e' : ad D.L ℂ y *ᵥ z = c • z) (c0 : 2 * c + 1 ≠ 0) : ad D.L ℂ x *ᵥ z = 0 := by
  have := base_scale_input (L := D.L) y x z
  rw [h _ (ad_grade_one_mem_grade_two u v), e, e', ad_smul, smul_mulVec, mulVec_smul] at this
  exact (smul_eq_zero_iff_right c0).1 (by linear_combination (norm := module) -this)
theorem jetNormSum_real_imag (p q : Vec2 n ℝ) : imaginaryBracketPairing D χ (permutationTags p + I • permutationTags q) = -2 * χ ⬝ᵥ ad D.L ℝ p *ᵥ q := by
  have : ad D.L ℂ (permutationTags p + I • permutationTags q) *ᵥ star (permutationTags p + I • permutationTags q) = (-2 * I) • permutationTags (ad D.L ℝ p *ᵥ q) := by
    rw [star_add, star_smul, star_complexify2, star_complexify2, star_def, conj_I, ad_add, ad_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
      mulVec_smul, ad_mulVec_self, ad_mulVec_self, ad_mul_vec_antisymm (permutationTags q), ad_of_real_mul_vec]
    module
  rw [imaginaryBracketPairing, this]; simp [permutationTags, dotProduct, Finset.mul_sum, mul_left_comm]
theorem jetNormSum_star (x : Vec2 n ℂ) : imaginaryBracketPairing D χ (star x) = -imaginaryBracketPairing D χ x := by rw [imaginaryBracketPairing, star_star, ad_mul_vec_antisymm, dotProduct_neg, neg_im, imaginaryBracketPairing]
theorem jetNormSum_smul (c : ℂ) (x : Vec2 n ℂ) : imaginaryBracketPairing D χ (c • x) = ‖c‖ ^ 2 * imaginaryBracketPairing D χ x := by
  rw [imaginaryBracketPairing, star_smul, ad_smul, smul_mulVec, mulVec_smul, smul_smul, dotProduct_smul, star_def, mul_conj, normSq_eq_norm_sq, smul_eq_mul,
    im_ofReal_mul, imaginaryBracketPairing]
theorem IsGradeOneNegEigenvector.neg2 (P : ArithmeticCompatibleForms D J χ) (u : IsGradeOneNegEigenvector D J x) (v : 0 ≤ imaginaryBracketPairing D χ x) : x = 0 := by
  obtain ⟨p, p1, q, -, rfl⟩ := exists_real_imaginary_decomposition u.1
  have e := u.2
  rw [ad_hodgePoint_mulVec u.1, mulVec_add, mulVec_smul, ad_of_real_mul_vec, ad_of_real_mul_vec] at e
  obtain rfl : q = (2 : ℝ) • ad D.L ℝ J *ᵥ p := funext fun i => by
    have := congrArg im (congrFun e i)
    simp [permutationTags] at this ⊢
    linarith
  rw [jetNormSum_real_imag, mulVec_smul, dotProduct_smul, smul_eq_mul] at v
  rw [show p = 0 from by_contra fun c => by linarith [P p p1 c]]
  exact funext fun i => by simp [permutationTags]
theorem IsGradeOneNegEigenvector.le (P : ArithmeticCompatibleForms D J χ) (u : IsGradeOneNegEigenvector D J x) : imaginaryBracketPairing D χ x ≤ 0 := (le_total _ _).elim id fun v => by simp [u.neg2 P v, imaginaryBracketPairing]
theorem Vbase.upperTail (P : ArithmeticCompatibleForms D J χ) (u : Vbase D J x) : 0 ≤ imaginaryBracketPairing D χ x := by simpa [jetNormSum_star] using u.intStep.le P
theorem IsIntegralAutomorph.monoElt (A : IsIntegralAutomorph D a) (x y : Vec2 n ℂ) : local_rules a *ᵥ ad D.L ℂ x *ᵥ y = ad D.L ℂ (local_rules a *ᵥ x) *ᵥ local_rules a *ᵥ y := (preservesLie_complexify A.hm).monoElt x y
theorem IsIntegralAutomorph.projection_zero_of_neg_eigenvector (A : IsIntegralAutomorph D a) (u : x ∈ G D ℂ 1) : jNumeratorPoly2 D ℂ *ᵥ local_rules a *ᵥ x = 0 := by
  have := congrArg (jNumeratorPoly2 D ℂ *ᵥ ·) (A.monoElt (splitting_map ℂ D.w) x)
  simpa only [(minimalBreakpoints _ _).1, A.w, ← W.eq_1, mem_grade_iff2.1 u, mem_grade_iff2.1 (proj_zero_mul_vec_mem_grade_zero _), Nat.cast_one, Nat.cast_zero, one_smul, zero_smul] using this
theorem IsIntegralAutomorph.weight_polynomial_matrix_bound (A : IsIntegralAutomorph D a) (y) (u : x ∈ G D ℂ 1) :
    hMulBound6 D ℂ *ᵥ local_rules a *ᵥ ad D.L ℂ y *ᵥ x = ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ local_rules a *ᵥ y) *ᵥ hMulBound6 D ℂ *ᵥ local_rules a *ᵥ x := by
  rw [A.monoElt, (minimalBreakpoints _ _).2.1, A.projection_zero_of_neg_eigenvector u, mulVec_zero, add_zero]
theorem IsIntegralAutomorph.basisThreePointLimit (A : IsIntegralAutomorph D a) (u : x ∈ G D ℂ 1) : imaginaryBracketPairing D χ (hMulBound6 D ℂ *ᵥ local_rules a *ᵥ x) = imaginaryBracketPairing D χ x := by
  have := congrArg (BinaryPolynomial2 D ℂ *ᵥ ·) (A.monoElt x (star x))
  simp only [A.fix _ (ad_grade_one_mem_grade_two u (star_mem_grade u)), (projections_of_mem_grade_two (ad_grade_one_mem_grade_two u (star_mem_grade u))).2.2, (minimalBreakpoints (local_rules a *ᵥ x) _).2.2, A.projection_zero_of_neg_eigenvector u, A.projection_zero_of_neg_eigenvector (star_mem_grade u), ad_zero, zero_mulVec,
    mulVec_zero, add_zero, zero_add] at this
  rw [imaginaryBracketPairing, imaginaryBracketPairing, this, ← cast_projections_real_complex.2.1, star_realCast_mulVec, star_realCast_mulVec]
theorem IsIntegralAutomorph.eq_zero_of_projected_neg_eigenvector (A : IsIntegralAutomorph D a) (P : ArithmeticCompatibleForms D J χ) (u : Vbase D J x) (v : IsGradeOneNegEigenvector D J (hMulBound6 D ℂ *ᵥ local_rules a *ᵥ x)) : x = 0 :=
  star_eq_zero.1 (u.intStep.neg2 P (by rw [jetNormSum_star, ← A.basisThreePointLimit u.1]; exact neg_nonneg.2 (v.le P)))
theorem IsIntegralAutomorph.projZero_idempotent (A : IsIntegralAutomorph D a) (x) : jNumeratorPoly2 D ℂ *ᵥ local_rules a *ᵥ jNumeratorPoly2 D ℂ *ᵥ x = jNumeratorPoly2 D ℂ *ᵥ local_rules a *ᵥ x := by
  conv_rhs => rw [← exists_scaled_trace_projection (D := D) x, mulVec_add, mulVec_add, mulVec_add, mulVec_add, A.projection_zero_of_neg_eigenvector (proj_one_mul_vec_mem_grade_one x), A.fix _ (rho_inv_mul_rho x), (projections_of_mem_grade_two (rho_inv_mul_rho x)).1, add_zero,
    add_zero]
variable (h : IsHodgeGenerator D J)
include h
theorem hodgePoint_mem_grade_zero : hodgePoint D J ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (ofReal_mem_weightSpace h.1)) (Submodule.smul_mem _ _ w0)
theorem ad_hodgePoint_grade_two (u : s ∈ G D ℂ 2) : ad D.L ℂ (hodgePoint D J) *ᵥ s = -s := by
  rw [ad_hodgePoint_mulVec u, ad_mulVec_of_grade_two (normalizedDeviationSum h) _ u, complex_degree_eq_zero_of_base_point h]; simp
theorem grade_one_eigen_decomposition (u : x ∈ G D ℂ 1) : IsGradeOneNegEigenvector D J (ad D.L ℂ (hodgePoint D J) *ᵥ x) ∧ Vbase D J (x + ad D.L ℂ (hodgePoint D J) *ᵥ x) := by
  have e : ∀ v ∈ G D ℝ 1, ad D.L ℂ (permutationTags J) *ᵥ ad D.L ℂ (permutationTags J) *ᵥ permutationTags v = -(4 : ℂ)⁻¹ • permutationTags v := fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two, ← mulVec_mulVec] at this
    rw [ad_of_real_mul_vec, ad_of_real_mul_vec, show ad D.L ℝ J *ᵥ _ = -(4 : ℝ)⁻¹ • v by linear_combination (norm := module) (4 : ℝ)⁻¹ • this]
    exact funext fun i => by simp [permutationTags]
  have e' : ad D.L ℂ (permutationTags J) *ᵥ ad D.L ℂ (permutationTags J) *ᵥ x = -(4 : ℂ)⁻¹ • x := by
    obtain ⟨p, p1, q, cartanForm_map_one, rfl⟩ := exists_real_imaginary_decomposition u
    simp only [mulVec_add, mulVec_smul, e p p1, e q cartanForm_map_one]; module
  have : ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x = -(ad D.L ℂ (hodgePoint D J) *ᵥ x) := by
    rw [ad_hodgePoint_mulVec (ad_mem_grade_of_grade_zero (hodgePoint_mem_grade_zero h) u), ad_hodgePoint_mulVec u, mulVec_sub, mulVec_smul, mulVec_smul, e']
    linear_combination (norm := module) I_mul_I • (-(4 : ℂ)⁻¹ • x)
  exact ⟨⟨ad_mem_grade_of_grade_zero (hodgePoint_mem_grade_zero h) u, this⟩, add_mem u (ad_mem_grade_of_grade_zero (hodgePoint_mem_grade_zero h) u), by rw [mulVec_add, this, add_neg_cancel]⟩
theorem ad_hodgePoint_cube (u : x ∈ G D ℂ 0) : ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x = ad D.L ℂ (hodgePoint D J) *ᵥ x := by
  have e : ∀ v ∈ G D ℝ 0, ad D.L ℂ (permutationTags J) *ᵥ ad D.L ℂ (permutationTags J) *ᵥ ad D.L ℂ (permutationTags J) *ᵥ permutationTags v = -(ad D.L ℂ (permutationTags J) *ᵥ permutationTags v) := fun v m => by
    have := (h.2.1 v m).1
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this
    rw [ad_of_real_mul_vec, ad_of_real_mul_vec, ad_of_real_mul_vec, this]
    exact funext fun i => ofReal_neg _
  have e' : ad D.L ℂ (permutationTags J) *ᵥ ad D.L ℂ (permutationTags J) *ᵥ ad D.L ℂ (permutationTags J) *ᵥ x = -(ad D.L ℂ (permutationTags J) *ᵥ x) := by
    obtain ⟨p, p1, q, cartanForm_map_one, rfl⟩ := exists_real_imaginary_decomposition u
    simp only [mulVec_add, mulVec_smul, e p p1, e q cartanForm_map_one]; module
  rw [ad_hodgePoint_mulVec (ad_mem_grade_of_grade_zero (hodgePoint_mem_grade_zero h) (ad_mem_grade_of_grade_zero (hodgePoint_mem_grade_zero h) u)), ad_hodgePoint_mulVec (ad_mem_grade_of_grade_zero (hodgePoint_mem_grade_zero h) u), ad_hodgePoint_mulVec u]
  simp only [Nat.cast_zero, mul_zero, zero_smul, sub_zero, mulVec_smul, e']
  linear_combination (norm := module) I_mul_I • (I • ad D.L ℂ (permutationTags J) *ᵥ x)
theorem grade_projections_commute_with_base_ad (x : Vec2 n ℂ) : jNumeratorPoly2 D ℂ *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x = ad D.L ℂ (hodgePoint D J) *ᵥ jNumeratorPoly2 D ℂ *ᵥ x ∧
    hMulBound6 D ℂ *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x = ad D.L ℂ (hodgePoint D J) *ᵥ hMulBound6 D ℂ *ᵥ x ∧
    BinaryPolynomial2 D ℂ *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x = ad D.L ℂ (hodgePoint D J) *ᵥ BinaryPolynomial2 D ℂ *ᵥ x := by
  simpa only [proj_of_mem_grade_zero (hodgePoint_mem_grade_zero h), ad_zero, zero_mulVec, add_zero] using minimalBreakpoints (D := D) (hodgePoint D J) x
theorem ad_mul_grade_two_eq_zero_of_eigen (u : ad D.L ℂ (hodgePoint D J) *ᵥ x = -x) (v : s ∈ G D ℂ 2) : ad D.L ℂ x *ᵥ s = 0 := by
  rw [← neg_neg x, ← u, ad_neg, neg_mulVec, ad_mulVec_of_grade_two (normalizedDeviationSum h) _ v, slotDegree_ad_eq_zero, mul_zero, zero_smul, neg_zero]
theorem imaginary_pairing_and_ad_vanishing (A : IsIntegralAutomorph D a) (B : IsIntegralAutomorph D b) (e : a * b = 1) {η : Vec2 n ℂ} (t : ad D.L ℂ (hodgePoint D J) *ᵥ η = -η)
    (f : ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ local_rules b *ᵥ (hodgePoint D J + η) = ad D.L ℂ (hodgePoint D J) *ᵥ local_rules b *ᵥ (hodgePoint D J + η)) :
    IsGradeOneNegEigenvector D J (hMulBound6 D ℂ *ᵥ η) ∧ (∀ χ, ArithmeticCompatibleForms D J χ → -imaginaryBracketPairing D χ (hMulBound6 D ℂ *ᵥ η) ≤ 4 * (permutationTags χ ⬝ᵥ BinaryPolynomial2 D ℂ *ᵥ η).im) ∧
      ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ local_rules a *ᵥ hodgePoint D J) *ᵥ (hMulBound6 D ℂ *ᵥ local_rules a *ᵥ splitting_map ℂ D.w + hMulBound6 D ℂ *ᵥ η) = 0 := by
  have P : ArithmeticCompatibleForms D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  have hMulInv15 : ∀ x, local_rules a *ᵥ local_rules b *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← complexify_mul, e, complexify_one, one_mulVec]
  have t0 : ad D.L ℂ (hodgePoint D J) *ᵥ jNumeratorPoly2 D ℂ *ᵥ η = -(jNumeratorPoly2 D ℂ *ᵥ η) := by rw [← (grade_projections_commute_with_base_ad h η).1, t, mulVec_neg]
  have t1 : IsGradeOneNegEigenvector D J (hMulBound6 D ℂ *ᵥ η) := ⟨proj_one_mul_vec_mem_grade_one η, by rw [← (grade_projections_commute_with_base_ad h η).2.1, t, mulVec_neg]⟩
  obtain ⟨c0, c1, c2⟩ : jNumeratorPoly2 D ℂ *ᵥ (hodgePoint D J + η) = hodgePoint D J + jNumeratorPoly2 D ℂ *ᵥ η ∧ hMulBound6 D ℂ *ᵥ (hodgePoint D J + η) = hMulBound6 D ℂ *ᵥ η ∧
    BinaryPolynomial2 D ℂ *ᵥ (hodgePoint D J + η) = BinaryPolynomial2 D ℂ *ᵥ η := by simp only [mulVec_add, proj_of_mem_grade_zero (hodgePoint_mem_grade_zero h), zero_add, and_self]
  have y2 : ∀ s ∈ G D ℂ 2, ad D.L ℂ (hodgePoint D J + η) *ᵥ s = -s ∧ ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ (hodgePoint D J + η)) *ᵥ s = -s := fun s u => by
    rw [c0, ad_add, ad_add, add_mulVec, add_mulVec, ad_hodgePoint_grade_two h u, ad_mul_grade_two_eq_zero_of_eigen h t u, ad_mul_grade_two_eq_zero_of_eigen h t0 u, add_zero, and_self]
  have theta_mem_projective_cone : ∀ x ∈ G D ℂ 1, IsGradeOneNegEigenvector D J (ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ (hodgePoint D J + η)) *ᵥ x) := fun x u => ⟨ad_mem_grade_of_grade_zero (proj_zero_mul_vec_mem_grade_zero _) u, by
    have j : ∀ x, ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ η) *ᵥ x = -(ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ η) *ᵥ x) +
      ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ η) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x := fun x => by rw [base_scale_input, t0, ad_neg, neg_mulVec]
    have r := (grade_one_eigen_decomposition h (ad_mem_grade_of_grade_zero (proj_zero_mul_vec_mem_grade_zero η) u)).1.2
    rw [j, mulVec_add, mulVec_neg, j, j, (grade_one_eigen_decomposition h u).1.2, mulVec_neg] at r
    rw [c0, ad_add, add_mulVec, mulVec_add, j, (grade_one_eigen_decomposition h u).1.2]
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • r⟩
  generalize hodgePoint D J + η = y at f c0 c1 c2 y2 theta_mem_projective_cone
  have dvd_of_hat_eq_zero : BinaryPolynomial2 D ℂ *ᵥ local_rules b *ᵥ y = 0 := by
    have := congrArg (BinaryPolynomial2 D ℂ *ᵥ ·) f
    simp only [(grade_projections_commute_with_base_ad h _).2.2, ad_hodgePoint_grade_two h (rho_inv_mul_rho _), mulVec_neg, neg_neg] at this
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  have hOneLeZ2 : Vbase D J (hMulBound6 D ℂ *ᵥ local_rules b *ᵥ y) := ⟨proj_one_mul_vec_mem_grade_one _, by
    have := congrArg (hMulBound6 D ℂ *ᵥ ·) f
    simp only [(grade_projections_commute_with_base_ad h _).2.1, (grade_one_eigen_decomposition h (proj_one_mul_vec_mem_grade_one _)).1.2] at this
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • this⟩
  have k := A.monoElt (splitting_map ℂ D.w) (local_rules b *ᵥ y)
  rw [hMulInv15, ← exists_scaled_trace_projection (D := D) (local_rules b *ᵥ y), dvd_of_hat_eq_zero, add_zero, ← W, mulVec_add, mem_grade_iff2.1 (proj_zero_mul_vec_mem_grade_zero _), mem_grade_iff2.1 (proj_one_mul_vec_mem_grade_one _), Nat.cast_zero, zero_smul, zero_add,
    Nat.cast_one, one_smul] at k
  have hFirstMulVecEq := congrArg (hMulBound6 D ℂ *ᵥ ·) k
  have hSecondMulVecEq := congrArg (BinaryPolynomial2 D ℂ *ᵥ ·) k
  simp only [(minimalBreakpoints (local_rules a *ᵥ _) y).2, A.w, ← W.eq_1, c1, c2, mem_grade_iff2.1 (proj_one_mul_vec_mem_grade_one _), mem_grade_iff2.1 (rho_inv_mul_rho _), Nat.cast_one, one_smul,
    ad_mul_vec_antisymm _ (jNumeratorPoly2 D ℂ *ᵥ y), (y2 _ (rho_inv_mul_rho _)).2, neg_neg] at hFirstMulVecEq hSecondMulVecEq
  have hSubSpec := A.eq_zero_of_projected_neg_eigenvector P hOneLeZ2 (hFirstMulVecEq ▸ ⟨add_mem (proj_one_mul_vec_mem_grade_one _) (neg_mem (theta_mem_projective_cone _ (proj_one_mul_vec_mem_grade_one _)).1), by
    rw [mulVec_add, mulVec_neg, t1.2, (theta_mem_projective_cone _ (proj_one_mul_vec_mem_grade_one _)).2, neg_add]⟩)
  have z0 : jNumeratorPoly2 D ℂ *ᵥ local_rules b *ᵥ y = local_rules b *ᵥ y := by simpa only [dvd_of_hat_eq_zero, hSubSpec, add_zero] using exists_scaled_trace_projection (D := D) (local_rules b *ᵥ y)
  rw [hSubSpec, mulVec_zero, mulVec_zero] at hFirstMulVecEq hSecondMulVecEq
  have tt : ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ η) *ᵥ hMulBound6 D ℂ *ᵥ η = 0 := by
    have r := (theta_mem_projective_cone _ t1.1).2
    rw [c0, ad_add, add_mulVec, t1.2, mulVec_add, mulVec_neg, t1.2, base_scale_input, t0, t1.2, ad_neg, neg_mulVec, mulVec_neg] at r
    linear_combination (norm := module) -r
  have U := add_mem (proj_one_mul_vec_mem_grade_one (D := D) (local_rules a *ᵥ splitting_map ℂ D.w)) (proj_one_mul_vec_mem_grade_one η)
  have u0 : ad D.L ℂ (jNumeratorPoly2 D ℂ *ᵥ y) *ᵥ (hMulBound6 D ℂ *ᵥ local_rules a *ᵥ splitting_map ℂ D.w + hMulBound6 D ℂ *ᵥ η) = 0 := by
    rw [mulVec_add, ← add_neg_eq_zero.1 hFirstMulVecEq.symm, c0, ad_add, add_mulVec, t1.2, tt, add_zero, add_neg_cancel]
  have hEvalDiff : ∀ χ, imaginaryBracketPairing D χ (hMulBound6 D ℂ *ᵥ local_rules a *ᵥ splitting_map ℂ D.w + hMulBound6 D ℂ *ᵥ η) - imaginaryBracketPairing D χ (hMulBound6 D ℂ *ᵥ η) = 4 * (permutationTags χ ⬝ᵥ BinaryPolynomial2 D ℂ *ᵥ η).im := fun χ => by
    have r : ∀ M : SquareMatrix n ℝ, local_rules M *ᵥ local_rules a *ᵥ splitting_map ℂ D.w = permutationTags (M *ᵥ a *ᵥ splitting_map ℝ D.w) := fun M => by rw [complexify_mulVec2, complexify_mulVec2, complexify_realCast_weight]; rfl
    obtain ⟨p, -, q, -, o⟩ := exists_real_imaginary_decomposition (proj_one_mul_vec_mem_grade_one (D := D) η)
    have hImDotEq := congrArg (fun v => (permutationTags χ ⬝ᵥ v).im) hSecondMulVecEq
    generalize BinaryPolynomial2 D ℂ *ᵥ η = ζ at hImDotEq ⊢
    rw [o, ← cast_projections_real_complex.2.1, r] at hImDotEq ⊢
    rw [← add_assoc, show permutationTags _ + permutationTags _ = permutationTags (_ + _) from funext fun _ => (ofReal_add _ _).symm, jetNormSum_real_imag, jetNormSum_real_imag, ad_add, add_mulVec, dotProduct_add]
    simp only [← cast_projections_real_complex.2.2, r, mulVec_add, mulVec_smul, ad_of_real_mul_vec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      show ∀ v, permutationTags χ ⬝ᵥ permutationTags v = ((χ ⬝ᵥ v : ℝ) : ℂ) from fun v => by simp [permutationTags, dotProduct]] at hImDotEq
    simp [-mulVec_mulVec] at hImDotEq
    linarith
  generalize hMulBound6 D ℂ *ᵥ local_rules a *ᵥ splitting_map ℂ D.w + hMulBound6 D ℂ *ᵥ η = u at U u0 hEvalDiff
  have hByMem : local_rules b *ᵥ y ∈ G D ℂ 0 := z0 ▸ proj_zero_mul_vec_mem_grade_zero _
  have hAdZero5 : ∀ x, Vbase D J x → ad D.L ℂ (local_rules b *ᵥ y) *ᵥ x = 0 := fun x v => A.eq_zero_of_projected_neg_eigenvector P ⟨ad_mem_grade_of_grade_zero hByMem v.1, by
    have r := (grade_one_eigen_decomposition h (ad_mem_grade_of_grade_zero hByMem v.1)).1.2
    rw [base_scale_input _ _ x, v.2, mulVec_zero, add_zero] at r ⊢
    rw [base_scale_input, f, v.2, mulVec_zero, add_zero] at r
    linear_combination (norm := module) (2 : ℂ)⁻¹ • r⟩ (by rw [A.weight_polynomial_matrix_bound _ v.1, hMulInv15]; exact theta_mem_projective_cone _ (proj_one_mul_vec_mem_grade_one _))
  have hAdMulVecZero : ad D.L ℂ (local_rules b *ᵥ y) *ᵥ hMulBound6 D ℂ *ᵥ local_rules b *ᵥ u = 0 := by rw [← z0, ← B.projZero_idempotent, ← B.weight_polynomial_matrix_bound _ U, u0, mulVec_zero, mulVec_zero]
  obtain ⟨cartanForm_map_one, hBuSpec⟩ := grade_one_eigen_decomposition h (proj_one_mul_vec_mem_grade_one (D := D) (local_rules b *ᵥ u))
  have up : Vbase D J (hMulBound6 D ℂ *ᵥ local_rules b *ᵥ u) := ⟨proj_one_mul_vec_mem_grade_one _, cartanForm_map_one.neg2 P (by
    have := hAdZero5 _ hBuSpec
    rw [mulVec_add, hAdMulVecZero, zero_add] at this
    rw [imaginaryBracketPairing, first_joint_of_inputs (y := local_rules b *ᵥ y) (c := 0) (fun s v => by rw [← B.fix s v, ← B.monoElt, (y2 s v).1, mulVec_neg]) cartanForm_map_one.1 cartanForm_map_one.intStep.1
      (by rw [this, zero_smul]) (by rw [hAdZero5 _ cartanForm_map_one.intStep, zero_smul]) (by simp)]
    simp)⟩
  refine ⟨t1, fun χ v => by linarith [hEvalDiff χ, up.upperTail v, B.basisThreePointLimit (χ := χ) U], ?_⟩
  have := A.weight_polynomial_matrix_bound (hodgePoint D J) up.1
  rw [up.2, mulVec_zero, mulVec_zero, eq_sub_of_add_eq (show hMulBound6 D ℂ *ᵥ local_rules b *ᵥ u + _ = _ by
    simpa only [B.projection_zero_of_neg_eigenvector U, zero_add] using exists_scaled_trace_projection (D := D) (local_rules b *ᵥ u)), mulVec_sub, hMulInv15, A.fix _ (rho_inv_mul_rho _), mulVec_sub, (projections_of_mem_grade_one U).2.1,
    (projections_of_mem_grade_two (rho_inv_mul_rho _)).2.1, sub_zero] at this
  exact this.symm
omit h in
theorem one_le_norm_det_of_eigenvalues {X : SquareMatrix n ℂ} (h : ∀ (c : ℂ) x, x ≠ 0 → X *ᵥ x = c • x → 1 ≤ ‖c‖) : 1 ≤ ‖X.det‖ := by
  rw [det_eq_prod_roots_charpoly]
  refine Multiset.prod_induction (fun z : ℂ => 1 ≤ ‖z‖) _ (fun a b u v => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le u v) norm_one.ge
    fun c u => ?_
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly X c).symm.trans (Polynomial.isRoot_of_mem_roots u))
  exact h c x x0 ((sub_eq_zero.1 (sub_mulVec _ _ x ▸ e)).symm.trans (funext fun i => by simp [scalar_apply, mulVec_diagonal]))
def gradeZeroNegEigenproj (D : ActionCompatibilityData n) (J : Vec2 n ℝ) : SquareMatrix n ℂ := (2 : ℂ)⁻¹ • (ad D.L ℂ (hodgePoint D J) - 1) * ad D.L ℂ (hodgePoint D J) * jNumeratorPoly2 D ℂ
def cartanForm_map_one (D : ActionCompatibilityData n) (J : Vec2 n ℝ) : SquareMatrix n ℂ := -(ad D.L ℂ (hodgePoint D J) * hMulBound6 D ℂ)
theorem one_le_norm_grade_one_det (B : IsIntegralAutomorph D b) : 1 ≤ ‖(1 + cartanForm_map_one D J * (local_rules b - 1)).det‖ := one_le_norm_det_of_eigenvalues fun c x x0 e => by
  have P : ArithmeticCompatibleForms D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  by_cases c1 : c = 1
  · rw [c1, norm_one]
  have hSmulClosed : ∀ (c : ℂ) x, IsGradeOneNegEigenvector D J x → IsGradeOneNegEigenvector D J (c • x) := fun c x u => ⟨Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rw [add_mulVec, one_mulVec, cartanForm_map_one, ← mulVec_mulVec, neg_mulVec, ← mulVec_mulVec] at e
  have u : IsGradeOneNegEigenvector D J x := by
    have := hSmulClosed (1 - c)⁻¹ _ (grade_one_eigen_decomposition h (proj_one_mul_vec_mem_grade_one ((local_rules b - 1) *ᵥ x))).1
    rwa [show _ *ᵥ _ *ᵥ _ = (1 - c) • x by linear_combination (norm := module) -e, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm c1))] at this
  rw [sub_mulVec, one_mulVec, mulVec_sub, (projections_of_mem_grade_one u.1).2.1, mulVec_sub, u.2] at e
  have v := (grade_one_eigen_decomposition h (proj_one_mul_vec_mem_grade_one (local_rules b *ᵥ x))).2
  have k := B.basisThreePointLimit (χ := h.2.2.1.choose) u.1
  rw [show hMulBound6 D ℂ *ᵥ local_rules b *ᵥ x = (hMulBound6 D ℂ *ᵥ local_rules b *ᵥ x + ad D.L ℂ (hodgePoint D J) *ᵥ hMulBound6 D ℂ *ᵥ local_rules b *ᵥ x) + c • x by
    linear_combination (norm := module) e] at k
  have u' := hSmulClosed c x u
  generalize _ + ad D.L ℂ (hodgePoint D J) *ᵥ _ = z at v k
  rw [imaginaryBracketPairing, star_add, ad_add, add_mulVec, mulVec_add, mulVec_add, first_joint_of_inputs (c := 0) (fun _ => ad_hodgePoint_grade_two h) v.1 u'.intStep.1 (by rw [v.2, zero_smul])
    (by rw [u'.intStep.2, zero_smul]) (by simp), first_joint_of_inputs (c := -1) (fun _ => ad_hodgePoint_grade_two h) u'.1 v.intStep.1 (by rw [u'.2, neg_one_smul])
    (by rw [v.intStep.2, neg_one_smul]) (by norm_num), add_zero, zero_add, dotProduct_add, add_im, ← imaginaryBracketPairing, ← imaginaryBracketPairing, jetNormSum_smul] at k
  have := v.upperTail P
  have := lt_of_not_ge (mt (u.neg2 P) x0)
  exact (one_le_sq_iff_one_le_abs _).1 (by nlinarith) |>.trans (abs_norm c).le
theorem det_projected_action_factorization (B : IsIntegralAutomorph D b) : (1 + (gradeZeroNegEigenproj D J + cartanForm_map_one D J + BinaryPolynomial2 D ℂ) * (local_rules b - 1)).det = (1 + gradeZeroNegEigenproj D J * (local_rules b - 1)).det * (1 + cartanForm_map_one D J * (local_rules b - 1)).det := by
  have hOneLeZ2 : gradeZeroNegEigenproj D J * (local_rules b - 1) * cartanForm_map_one D J = 0 := matrix_ext_of_mul_vec fun v => by
    have u := neg_mem (ad_mem_grade_of_grade_zero (hodgePoint_mem_grade_zero h) (proj_one_mul_vec_mem_grade_one v))
    simp only [gradeZeroNegEigenproj, cartanForm_map_one, ← mulVec_mulVec, neg_mulVec, sub_mulVec (local_rules b), one_mulVec, mulVec_sub (jNumeratorPoly2 D ℂ), B.projection_zero_of_neg_eigenvector u, (projections_of_mem_grade_one u).1, sub_zero,
      mulVec_zero, zero_mulVec]
  have dvd_of_hat_eq_zero : (local_rules b - 1) * BinaryPolynomial2 D ℂ = 0 := matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, sub_mulVec, B.fix _ (rho_inv_mul_rho v), one_mulVec, sub_self, zero_mulVec]
  generalize local_rules b - 1 = c at hOneLeZ2 dvd_of_hat_eq_zero
  rw [show 1 + (gradeZeroNegEigenproj D J + cartanForm_map_one D J + BinaryPolynomial2 D ℂ) * c = (1 + gradeZeroNegEigenproj D J * c) * (1 + cartanForm_map_one D J * c) * (1 + BinaryPolynomial2 D ℂ * c) by
    linear_combination (norm := noncomm_ring) -(hOneLeZ2 * c * (1 + BinaryPolynomial2 D ℂ * c)) - (gradeZeroNegEigenproj D J + cartanForm_map_one D J) * dvd_of_hat_eq_zero * c, det_mul, det_mul,
    det_one_add_mul_comm (BinaryPolynomial2 D ℂ), dvd_of_hat_eq_zero, add_zero, det_one, mul_one]
theorem exists_det_lower_and_orbit_norm_bound (cone : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) : ∃ C : ℝ, ∀ a b J', IsIntegralAutomorph D a → IsIntegralAutomorph D b → a * b = 1 → J' ∈ tailComplementSum D J → jNumeratorPoly2 D ℂ *ᵥ local_rules a *ᵥ hodgePoint D J = hodgePoint D J' →
    1 ≤ ‖(1 + gradeZeroNegEigenproj D J * (local_rules b - 1)).det‖ ∧ ‖J'‖ ≤ C * ‖(1 + gradeZeroNegEigenproj D J * (local_rules b - 1)).det‖ ^ 2 := by
  obtain ⟨m, L', α, β, A⟩ := exists_integral_adjoints D
  obtain ⟨c1, -, -, -, C, _, c2, -⟩ := cone ⟨m, L', _, A.periodPoints2 h⟩
  obtain ⟨K, -, k⟩ := ((hqMem3 ℝ α).mulVecLin.domRestrict (G D ℝ 0 ⊓ ⨅ z ∈ {z ∈ G D ℝ 0 | hqMem3 ℝ α *ᵥ z = 0},
    LinearMap.ker (dotProductBilin ℝ ℝ z ∘ₗ (killingMatrix2 D.L ℝ).mulVecLin))).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun ⟨d, d0, d1⟩ q => by
      simp only [SetLike.mem_coe, Submodule.mem_iInf] at d1
      exact Subtype.ext (A.matrixCentralizer h d0 q (d1 _ ⟨w0, A.annihilates_weight_vector⟩) (d1 _ ⟨d0, q⟩)))
  refine ⟨‖J‖ + K * (C + ‖hqMem3 ℝ α *ᵥ J‖), fun a b J' hAa Ab e p f => ?_⟩
  have hMulInv15 : hqMem3 ℂ α * hqMem3 ℂ β = 1 := by rw [← ratCastMatrix_mul2, A.inv, ratCastMatrix_one]
  have hAdDiffZero : ∀ v, jNumeratorPoly2 D ℂ * ad D.L ℂ (hqMem3 ℂ β *ᵥ hqMem3 ℂ α *ᵥ v - v) = 0 := fun v => A.hKerIff.1 (by rw [mulVec_sub, A.alpha_beta_mulVec, sub_self])
  have t : ∀ a b, IsIntegralAutomorph D a → a * b = 1 → hqMem3 ℂ α * local_rules a * hqMem3 ℂ β * hqMem3 ℂ α = hqMem3 ℂ α * local_rules a := fun a b u e => matrix_ext_of_mul_vec fun v => by
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, A.hKerIff, (preservesLie_complexify u.hm).ad_mulVec_eq_conj (g' := local_rules b) (by rw [← complexify_mul, e, complexify_one])]
    refine matrix_ext_of_mul_vec fun z => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← u.projZero_idempotent, mulVec_mulVec _ (jNumeratorPoly2 D ℂ) (ad D.L ℂ _), hAdDiffZero, zero_mulVec, mulVec_zero,
      mulVec_zero, zero_mulVec]
  have t1 := t a b hAa e
  have st : (hqMem3 ℂ α * local_rules a * hqMem3 ℂ β).map star = hqMem3 ℂ α * local_rules a * hqMem3 ℂ β := by ext; simp [mul_apply, hqMem3, local_rules]
  have hProductEqOne : hqMem3 ℂ α * local_rules a * hqMem3 ℂ β * (hqMem3 ℂ α * local_rules b * hqMem3 ℂ β) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1, Matrix.mul_assoc _ (local_rules a), ← complexify_mul, e, complexify_one, Matrix.mul_one, hMulInv15]
  have am : ∀ J, hqMem3 ℂ α *ᵥ hodgePoint D J = -I • permutationTags (hqMem3 ℝ α *ᵥ J) := fun J => by
    rw [hodgePoint, mulVec_sub, mulVec_smul, mulVec_smul, A.annihilates_weight_vector, smul_zero, sub_zero, complexify_mulVec2, ← map_rat_matrix ofRealHom]; rfl
  have d1 : (1 + gradeZeroNegEigenproj D J * (local_rules b - 1)).det = (1 + (hqMem3 ℂ α * local_rules b * hqMem3 ℂ β - 1) * Datum2.pm ⟨m, L', _, A.periodPoints2 h⟩ (hqMem3 ℝ α *ᵥ J)).det := by
    have e1 : gradeZeroNegEigenproj D J = gradeZeroNegEigenproj D J * hqMem3 ℂ β * hqMem3 ℂ α := matrix_ext_of_mul_vec fun v => by
      have := congrArg (· *ᵥ hodgePoint D J) (hAdDiffZero v)
      simp only [← mulVec_mulVec, ad_mul_vec_antisymm _ (hodgePoint D J), mulVec_neg, (grade_projections_commute_with_base_ad h _).1, zero_mulVec, neg_eq_zero, mulVec_sub, sub_eq_zero] at this
      simp only [gradeZeroNegEigenproj, ← mulVec_mulVec, this]
    have e2 : hqMem3 ℂ α * gradeZeroNegEigenproj D J = Datum2.pm ⟨m, L', _, A.periodPoints2 h⟩ (hqMem3 ℝ α *ᵥ J) * hqMem3 ℂ α := matrix_ext_of_mul_vec fun v => by
      simp only [gradeZeroNegEigenproj, Datum2.pm, Datum2.complexAdjoint, pow_two, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, A.alpha_ad_mulVec2, am, ad_smul]
      rw [mulVec_mulVec v, A.alpha_mul_projZero]
      linear_combination (norm := module) I_mul_I • ((2 : ℂ)⁻¹ • ad L' ℂ (permutationTags (hqMem3 ℝ α *ᵥ J)) *ᵥ ad L' ℂ (permutationTags (hqMem3 ℝ α *ᵥ J)) *ᵥ hqMem3 ℂ α *ᵥ v)
    have t2 := t b a Ab (mul_eq_one_comm.1 e)
    generalize hqMem3 ℂ α * local_rules b * hqMem3 ℂ β = b' at t2
    rw [e1, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_sub, ← t2, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc b',
      ← Matrix.mul_assoc (hqMem3 ℂ α), e2, Matrix.mul_assoc _ (hqMem3 ℂ α), hMulInv15, Matrix.mul_one, sub_mul, one_mul]
  have ay : (hqMem3 ℂ α * local_rules a * hqMem3 ℂ β) *ᵥ permutationTags (hqMem3 ℝ α *ᵥ J) = permutationTags (hqMem3 ℝ α *ᵥ J') := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    show -I • _ = -I • _
    rw [← mulVec_smul, ← am, ← am, mulVec_mulVec, t1, ← f, mulVec_mulVec _ _ (jNumeratorPoly2 D ℂ), A.alpha_mul_projZero, mulVec_mulVec])
  have hm : harm L' (hqMem3 ℂ α * local_rules a * hqMem3 ℂ β) := fun u => matrix_ext_of_mul_vec fun v => by
    rw [← mulVec_mulVec, ← A.alpha_beta_mulVec u, ← A.alpha_beta_mulVec v, ← A.alpha_ad_mulVec2, ← mulVec_mulVec _ (ad L' ℂ _)]
    simp only [mulVec_mulVec _ (hqMem3 ℂ α * local_rules a * hqMem3 ℂ β) (hqMem3 ℂ α), t1]
    simp only [← mulVec_mulVec, hAa.monoElt, A.alpha_ad_mulVec2]
  generalize hqMem3 ℂ α * local_rules a * hqMem3 ℂ β = a' at st hProductEqOne ay hm
  generalize hqMem3 ℂ α * local_rules b * hqMem3 ℂ β = b' at hProductEqOne d1
  have hBaseComponent := A.maps_to_hermitian_domain h (mem_connectedComponentIn h)
  have theta_mem_projective_cone := A.maps_to_hermitian_domain h p
  have u := isUnit_det_of_right_inverse hProductEqOne
  have g := (c1 a' ⟨u, hm⟩ _ hBaseComponent _ ⟨theta_mem_projective_cone, by rw [ay, sub_self, mulVec_zero]⟩).2.2
  obtain ⟨g1, g2, hPairSpec, -⟩ := c2 _ theta_mem_projective_cone
  have nm := ZeroHomClass.bound_of_antilipschitz _ k ⟨J' - J, sub_mem (S := Submodule ℝ _) (tailComplementSum.is_integral_saturated p).1 h.1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf]; exact fun z v => (A.share_channel_of_mem_component h p).2 z v.1 v.2⟩
  replace nm : ‖J' - J‖ ≤ K * ‖hqMem3 ℝ α *ᵥ J' - hqMem3 ℝ α *ᵥ J‖ := nm.trans_eq (congrArg (K * ‖·‖) (mulVec_sub (hqMem3 ℝ α) J' J))
  have hAdCubeEqNeg : ad L' ℂ (permutationTags (hqMem3 ℝ α *ᵥ J)) * (ad L' ℂ (permutationTags (hqMem3 ℝ α *ᵥ J)) * ad L' ℂ (permutationTags (hqMem3 ℝ α *ᵥ J))) = -ad L' ℂ (permutationTags (hqMem3 ℝ α *ᵥ J)) := by
    have := congrArg ofRealHom.mapMatrix (A.periodPoints2 h).1
    rw [map_pow, map_neg, pow_three] at this
    rw [ad_complexify]; exact this
  clear c1 c2 k
  have hComplexJ := killing_det_ne_zero (R := ℂ) (A.periodPoints2 h)
  have hAdJ := ad_transpose_killing (L := L') (permutationTags (hqMem3 ℝ α *ᵥ J))
  have hKillingMulEq : killingMatrix2 L' ℂ * b' = a'ᵀ * killingMatrix2 L' ℂ := by rw [← mul_one (a'ᵀ * _), ← hProductEqOne, ← mul_assoc, hm.killingMatrix2 hProductEqOne]
  rw [st, nonsing_inv_mul_cancel_right _ _ u] at g
  simp only [EntrywiseAnalyticAt.tensor2, Datum2.idx5, Datum2.co, Datum2.e2, Datum2.pm, Datum2.bracket2, Datum2.complexAdjoint, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_mulVec_self, mulVec_zero, smul_zero,
    sub_zero, star_zero, neg_zero, ad_zero, mul_zero, add_zero, mul_one] at g d1
  generalize ad L' ℂ (permutationTags (hqMem3 ℝ α *ᵥ J)) = Y at g d1 hAdCubeEqNeg hAdJ
  have pp : -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) * -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) := by
    simp only [neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, hAdCubeEqNeg, mul_neg]
    linear_combination (norm := module) I_mul_I • ((4 : ℂ)⁻¹ • (Y * Y))
  have hAdZero5 : killingMatrix2 L' ℂ * (2 : ℂ)⁻¹ • (I • Y - Y * Y) = (-((2 : ℂ)⁻¹ • (I • Y + Y * Y)))ᵀ * killingMatrix2 L' ℂ := by
    simp only [transpose_neg, transpose_smul, transpose_add, transpose_mul, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub,
      mul_assoc, hAdJ, mul_neg, ← mul_assoc Yᵀ (killingMatrix2 L' ℂ), neg_neg]
    module
  generalize -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = pl at g pp hAdZero5
  generalize (2 : ℂ)⁻¹ • (I • Y - Y * Y) = pm at d1 hAdZero5
  have d2 : (1 + (b' - 1) * pm).det = (pl * a' * pl + (1 - pl)).det := mul_left_cancel₀ hComplexJ (by
    rw [show pl * a' * pl + (1 - pl) = 1 + pl * (a' - 1) * pl by linear_combination (norm := noncomm_ring) pp, det_one_add_mul_comm _ pl,
      ← mul_assoc pl, pp, ← det_mul, ← det_transpose (1 + pl * _), mul_comm (det _), ← det_mul]
    simp only [transpose_add, transpose_mul, transpose_sub, transpose_one]
    exact congrArg det (by linear_combination (norm := noncomm_ring) hKillingMulEq * pm + (a'ᵀ - 1) * hAdZero5))
  rw [pp, add_sub_cancel, det_one, norm_one, ← d2, ← d1, ← pow_two] at g
  have δ0 := norm_nonneg (1 + gradeZeroNegEigenproj D J * (local_rules b - 1)).det
  generalize ‖(1 + gradeZeroNegEigenproj D J * (local_rules b - 1)).det‖ = δ at g δ0
  have hOneLeDeltaSq : 1 ≤ δ ^ 2 := by nlinarith
  have a1 : ‖hqMem3 ℝ α *ᵥ J'‖ ≤ C * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hPairSpec (sq_nonneg δ)
    rwa [mul_assoc, g, mul_one] at this
  have a2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 (le_mul_of_one_le_right (norm_nonneg (hqMem3 ℝ α *ᵥ J)) hOneLeDeltaSq))) K.2
  exact ⟨by nlinarith, by
    linarith [norm_le_insert' J' J, le_mul_of_one_le_right (norm_nonneg J) hOneLeDeltaSq, show (K : ℝ) * _ ≤ K * _ from a2]⟩
end MixedShimura3.productCoeff
