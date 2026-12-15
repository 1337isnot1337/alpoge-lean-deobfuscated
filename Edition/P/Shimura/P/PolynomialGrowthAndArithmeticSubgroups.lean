/- Reading edition
Defines subalgebras of polynomially bounded real and matrix valued functions, builds a
positive definite discriminant form with an invertible Gram matrix, and characterises
arithmetic subgroups as finite index subgroups of the integral automorphism hull.
-/

import P.Shimura.G.GradedAutomorphismsOfHermitianDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.S
open Matrix Complex PureShimura2 PureShimura2.L Set
open MixedShimura2 (local_rules)
variable {n : ℕ} {D : ActionCompatibilityData n} {y v : Vec2 n ℝ} {s μ μ₀ : Vec2 n ℂ} {a c c' : SquareMatrix n ℝ} {ι : Type} (ρ : ι → Vec2 n ℂ) {χ : Vec2 n ℚ}

def RepresentationData : Subalgebra ℝ (ι → ℝ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, |f t| ≤ C * (1 + ‖ρ t‖) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => by
    rw [Pi.mul_apply, abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h t) (h' t) (abs_nonneg _) ((abs_nonneg _).trans (h t))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C + C', N + N', fun t => by
    have p : ∀ k, 1 ≤ (1 + ‖ρ t‖) ^ k := fun k => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    rw [pow_add, add_mul, ← mul_assoc, mul_left_comm C']
    exact (abs_add_le _ _).trans (add_le_add ((h t).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h t)) (p _)))
      ((h' t).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (h' t)) (p _))))⟩
  algebraMap_mem' x := ⟨|x|, 0, fun t => by simp⟩
theorem mem_of_abs_le_mem {f g : ι → ℝ} (h : g ∈ RepresentationData ρ) (e : ∀ t, |f t| ≤ g t) : f ∈ RepresentationData ρ :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans (h t))
theorem const_mem7 (x : ℝ) : (fun _ => x) ∈ RepresentationData ρ := (RepresentationData ρ).algebraMap_mem x
theorem finset_sum_mem2 {κ : Type} [Fintype κ] {f : κ → ι → ℝ} (h : ∀ k, f k ∈ RepresentationData ρ) : (fun t => ∑ k, f k t) ∈ RepresentationData ρ :=
  Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
def BoundedEntries : Subalgebra ℝ (ι → SquareMatrix n ℝ) where
  carrier := {F | ∀ i j, (fun t => F t i j) ∈ RepresentationData ρ}
  mul_mem' h h' i j := finset_sum_mem2 ρ fun k => mul_mem (h i k) (h' k j)
  add_mem' h h' i j := add_mem (h i j) (h' i j)
  algebraMap_mem' _ _ _ := const_mem7 ρ _
theorem const_matrix_mem (A : SquareMatrix n ℝ) : (fun _ => A) ∈ BoundedEntries ρ := fun _ _ => const_mem7 ρ _
theorem bilinear_entry_mem {F : ι → SquareMatrix n ℝ} (h : F ∈ BoundedEntries ρ) (u v : Vec2 n ℝ) : (fun t => u ⬝ᵥ F t *ᵥ v) ∈ RepresentationData ρ :=
  finset_sum_mem2 ρ fun i => mul_mem (const_mem7 ρ _) (finset_sum_mem2 ρ fun j => mul_mem (h i j) (const_mem7 ρ _))
theorem ad_comp_mulVec_mem (f : ℂ →ₗ[ℝ] ℝ) (P : SquareMatrix n ℂ) : (fun t => ad D.L ℝ (f ∘ (P *ᵥ ρ t))) ∈ BoundedEntries ρ := fun i j =>
  let T := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ adLinear D.L ℝ ∘ₗ f.compLeft _ ∘ₗ P.mulVecLin.restrictScalars ℝ)
  ⟨‖T‖, 1, fun t => (T.le_opNorm (ρ t)).trans (mul_le_mul_of_nonneg_left (by simp) (norm_nonneg _))⟩
theorem expTrunc_mem_of_ad_mem {x : ι → Vec2 n ℝ} (h : (fun t => ad D.L ℝ (x t)) ∈ BoundedEntries ρ) : (fun t => truncatedExpAd D (x t)) ∈ BoundedEntries ρ ∧ (fun t => truncatedExpAd D (-x t)) ∈ BoundedEntries ρ :=
  ⟨add_mem (add_mem (one_mem _) h) ((BoundedEntries ρ).smul_mem (pow_mem h 2) _), by
    simp only [truncatedExpAd, ad_neg]
    exact add_mem (add_mem (one_mem _) (neg_mem h)) ((BoundedEntries ρ).smul_mem (pow_mem (neg_mem h) 2) _)⟩

def logHeight2 (D : ActionCompatibilityData n) (x : Vec2 n ℝ) : Vec2 n ℝ := jNumeratorPoly2 D ℝ *ᵥ x - slotDegree D ℝ x • splitting_map ℝ D.w
def gradedQuadraticForm (D : ActionCompatibilityData n) (χ : Vec2 n ℚ) (y x : Vec2 n ℝ) : ℝ := -(logHeight2 D x ⬝ᵥ (killingMatrix2 D.L ℝ * twistMatrix D.L y) *ᵥ logHeight2 D x) + slotDegree D ℝ x ^ 2 +
  splitting_map ℝ χ ⬝ᵥ (ad D.L ℝ (hMulBound6 D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ hMulBound6 D ℝ *ᵥ x + (BinaryPolynomial2 D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial2 D ℝ *ᵥ x
def IntegralOverCoordinates (D : ActionCompatibilityData n) (χ : Vec2 n ℚ) : SquareMatrix n ℝ := killingMatrix2 D.L ℝ + productCoeff D ℝ χ + (BinaryPolynomial2 D ℝ)ᵀ * BinaryPolynomial2 D ℝ
theorem quadMatrix_dotProduct_apply (u z : Vec2 n ℝ) : u ⬝ᵥ IntegralOverCoordinates D χ *ᵥ z = u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z - splitting_map ℝ χ ⬝ᵥ ad D.L ℝ (hMulBound6 D ℝ *ᵥ u) *ᵥ hMulBound6 D ℝ *ᵥ z +
    (BinaryPolynomial2 D ℝ *ᵥ u) ⬝ᵥ BinaryPolynomial2 D ℝ *ᵥ z := by
  rw [IntegralOverCoordinates, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, pairingForm_dotProduct, ← mulVec_mulVec z, dotProduct_mulVec u _ᵀ, vecMul_transpose,
    sub_eq_add_neg]
section
variable (h : IsHodgeGenerator D y) (p : ArithmeticCompatibleForms D y (splitting_map ℝ χ))
include h p
theorem discriminant_pos_of_ne_zero {x : Vec2 n ℝ} (z : x ≠ 0) : 0 < gradedQuadraticForm D χ y x := by
  have a : logHeight2 D x ≠ 0 → logHeight2 D x ⬝ᵥ (killingMatrix2 D.L ℝ * twistMatrix D.L y) *ᵥ logHeight2 D x < 0 := fun c =>
    (h.2.1 _ (sub_mem (proj_zero_mul_vec_mem_grade_zero x) ((G D ℝ 0).smul_mem _ w0))).2 c (by rw [← slotDegree_projZero]; exact traceOrthogonal (normalizedDeviationSum h) _)
  have b := p _ (proj_one_mul_vec_mem_grade_one x)
  rw [mulVec_mulVec] at b
  have a' : logHeight2 D x ⬝ᵥ (killingMatrix2 D.L ℝ * twistMatrix D.L y) *ᵥ logHeight2 D x ≤ 0 := (eq_or_ne (logHeight2 D x) 0).elim (fun e => by simp [e]) fun e => (a e).le
  have b' : 0 ≤ splitting_map ℝ χ ⬝ᵥ (ad D.L ℝ (hMulBound6 D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ hMulBound6 D ℝ *ᵥ x :=
    (eq_or_ne (hMulBound6 D ℝ *ᵥ x) 0).elim (fun e => by simp [e, -mulVec_mulVec]) fun e => (b e).le
  have c' : 0 ≤ (BinaryPolynomial2 D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial2 D ℝ *ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have d := sq_nonneg (slotDegree D ℝ x)
  refine not_le.1 fun q => z ?_
  rw [gradedQuadraticForm] at q
  have e0 : logHeight2 D x = 0 := by_contra fun e => by linarith [a e]
  rw [logHeight2, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (show slotDegree D ℝ x ^ 2 = 0 by linarith), zero_smul, sub_zero] at e0
  rw [← exists_scaled_trace_projection (D := D) x, e0, show hMulBound6 D ℝ *ᵥ x = 0 from by_contra fun e => by linarith [b e],
    dotProduct_self_eq_zero.1 (show (BinaryPolynomial2 D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial2 D ℝ *ᵥ x = 0 by linarith), add_zero, add_zero]
theorem exists_coord_bound_by_discriminant : ∃ ε > 0, ∀ x i, |x i| ≤ 1 + ε * gradedQuadraticForm D χ y x := by
  obtain ⟨ε, e, q⟩ := (isCompact_sphere (0 : Vec2 n ℝ) 1).exists_forall_le' (f := gradedQuadraticForm D χ y) (a := 0)
    (Continuous.continuousOn (by unfold gradedQuadraticForm logHeight2 slotDegree; fun_prop)) fun x m => discriminant_pos_of_ne_zero h p (by rintro rfl; simp at m)
  refine ⟨ε⁻¹, inv_pos.2 e, fun x i => (norm_le_pi_norm x i).trans ?_⟩
  obtain rfl | z := eq_or_ne x 0
  · simp [gradedQuadraticForm, logHeight2, slotDegree]
  obtain ⟨t, u, m, p, rfl⟩ : ∃ t : ℝ, ∃ u : Vec2 n ℝ, ‖u‖ = 1 ∧ 0 < t ∧ x = t • u :=
    ⟨‖x‖, ‖x‖⁻¹ • x, by simp [norm_smul, z], norm_pos_iff.2 z, (smul_inv_smul₀ (norm_ne_zero_iff.2 z) x).symm⟩
  have e1 : logHeight2 D (t • u) = t • logHeight2 D u := by simp only [logHeight2, slotDegree, mulVec_smul, smul_dotProduct, smul_sub, smul_assoc]
  have e2 : gradedQuadraticForm D χ y (t • u) = t ^ 2 * gradedQuadraticForm D χ y u := by
    simp only [gradedQuadraticForm, e1, slotDegree, mulVec_smul, smul_dotProduct, dotProduct_smul, ad_smul, smul_mul_assoc, smul_mulVec, smul_eq_mul]; ring
  have := (one_le_inv_mul₀ e).2 (q u (by simpa using m))
  rw [e2, norm_smul, m, Real.norm_of_nonneg p.le, mul_left_comm]
  nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left this (sq_nonneg t)]
theorem quadMatrix_det_isUnit : IsUnit (IntegralOverCoordinates D χ).det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (IntegralOverCoordinates D χ).mulVecLin).2 fun z e => by_contra fun c => (discriminant_pos_of_ne_zero h p c).ne' (by
  have f : ∀ u, _ = (0 : ℝ) := fun u => (quadMatrix_dotProduct_apply u z).symm.trans (by rw [show IntegralOverCoordinates D χ *ᵥ z = 0 from e, dotProduct_zero])
  have hProj : ∀ u, killingMatrix2 D.L ℝ *ᵥ jNumeratorPoly2 D ℝ *ᵥ u = killingMatrix2 D.L ℝ *ᵥ u := fun u => by
    conv_rhs => rw [← exists_scaled_trace_projection (D := D) u, mulVec_add, mulVec_add, killing_mulVec_pos_grade_eq_zero (proj_one_mul_vec_mem_grade_one u), killing_mulVec_pos_grade_eq_zero (rho_inv_mul_rho u), add_zero, add_zero]
  have k : ∀ u, u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z = 0 := fun u => by
    rw [killing_symm, ← hProj, killing_symm]; simpa [proj_of_mem_grade_zero (proj_zero_mul_vec_mem_grade_zero u), ad_zero, -mulVec_mulVec] using f (jNumeratorPoly2 D ℝ *ᵥ u)
  have t : slotDegree D ℝ z = 0 := by rw [weight_eq_killing_quotient, killing_symm z, k, mul_zero]
  have m := ad_mem_grade h.1 (proj_one_mul_vec_mem_grade_one z)
  have f1 := f (ad D.L ℝ y *ᵥ hMulBound6 D ℝ *ᵥ z)
  have f2 := f (BinaryPolynomial2 D ℝ *ᵥ z)
  rw [k, (projections_of_mem_grade_one m).2.1, (projections_of_mem_grade_one m).2.2, ad_mul_vec_antisymm] at f1
  rw [k, (projections_of_mem_grade_two (rho_inv_mul_rho z)).2.1, (projections_of_mem_grade_two (rho_inv_mul_rho z)).2.2, ad_zero] at f2
  rw [gradedQuadraticForm, logHeight2, t, zero_smul, sub_zero, ← mulVec_mulVec, ← mulVec_mulVec, killing_symm, hProj, k]
  simp only [dotProduct_neg, zero_dotProduct, zero_mulVec, dotProduct_zero] at f1 f2
  linarith)))
end
theorem quadratic_form_and_matrix_invariant (h : IsHodgeGenerator D y) (hc : harm D.L c) (e : c * c' = 1) (w : c *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w) (f : ∀ s ∈ G D ℝ 2, c *ᵥ s = s) :
    (∀ x, gradedQuadraticForm D χ (c *ᵥ y) (c *ᵥ x) = gradedQuadraticForm D χ y x) ∧ cᵀ * IntegralOverCoordinates D χ * c = IntegralOverCoordinates D χ := by
  have p : ∀ x, jNumeratorPoly2 D ℝ *ᵥ c *ᵥ x = c *ᵥ jNumeratorPoly2 D ℝ *ᵥ x ∧ hMulBound6 D ℝ *ᵥ c *ᵥ x = c *ᵥ hMulBound6 D ℝ *ᵥ x ∧ BinaryPolynomial2 D ℝ *ᵥ c *ᵥ x = BinaryPolynomial2 D ℝ *ᵥ x := fun x => by
    have := uniqueness_of_components (mul_vec_mem_grade_of_fix_weight hc w (proj_zero_mul_vec_mem_grade_zero x)) (mul_vec_mem_grade_of_fix_weight hc w (proj_one_mul_vec_mem_grade_one x)) (mul_vec_mem_grade_of_fix_weight hc w (rho_inv_mul_rho x))
    rwa [← mulVec_add, ← mulVec_add, exists_scaled_trace_projection, f _ (rho_inv_mul_rho x)] at this
  have k : ∀ u v, (c *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ c *ᵥ v = u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hc.killingMatrix2 e]
  refine ⟨fun x => ?_, matrix_ext_of_dot_mul_vec fun u z => ?_⟩
  · have t : slotDegree D ℝ (c *ᵥ x) = slotDegree D ℝ x := by rw [weight_eq_killing_quotient, weight_eq_killing_quotient, ← k x, w]
    have g : logHeight2 D (c *ᵥ x) = c *ᵥ logHeight2 D x := by rw [logHeight2, logHeight2, t, (p x).1, mulVec_sub, mulVec_smul, w]
    simp only [gradedQuadraticForm, t, g, p, hc.twistMatrix e, ← mulVec_mulVec, ← hc.monoElt, k, f _ (ad_mem_grade_two2 (proj_one_mul_vec_mem_grade_one x) (ad_mem_grade h.1 (proj_one_mul_vec_mem_grade_one x)))]
    rw [mulVec_mulVec _ c', mul_eq_one_comm.1 e,         one_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [quadMatrix_dotProduct_apply, p, k, ← hc.monoElt, f _ (ad_mem_grade_two2 (proj_one_mul_vec_mem_grade_one u) (proj_one_mul_vec_mem_grade_one z))]
theorem period_projection_coordinates (h : IsHodgeGenerator D y) (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : (-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (jNumeratorPoly2 D ℂ *ᵥ periodPoint D y v s) = y ∧
    ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (hMulBound6 D ℂ *ᵥ periodPoint D y v s) = v ∧ reLm ∘ (BinaryPolynomial2 D ℂ *ᵥ periodPoint D y v s) = reLm ∘ s := by
  obtain ⟨a, b, c⟩ := liftPair_coordinate_components h hWitness hs
  rw [a, b, c, ad_complexify_mulVec, ad_complexify_mulVec]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [permutationTags, splitting_map]
theorem diagonal_equalizer_stable {y' : Vec2 n ℝ} {s' : Vec2 n ℂ} (h : IsHodgeGenerator D y) (h' : IsHodgeGenerator D y') (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) (b : IsAut2 D μ₀ a)
    (e : local_rules a *ᵥ periodPoint D y 0 s = periodPoint D y' 0 s') : (truncatedExpAd D (reLm ∘ s - reLm ∘ s') * a) *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w ∧
      (truncatedExpAd D (reLm ∘ s - reLm ∘ s') * a) *ᵥ y = y' := by
  rw [liftPair_zero_eq h hs, liftPair_zero_eq h' hs', m₀, m₀, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, ← complexify_weight_cast, complexify_mulVec3, complexify_mulVec3, hFixC b.2.2.1 hs] at e
  have m := sub_mem (comp_mem_real_grade reLm hs) (comp_mem_real_grade reLm hs')
  have m' := sub_mem (comp_mem_real_grade imLm hs) (comp_mem_real_grade imLm hs')
  have e1 : a *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w + (2 : ℝ) • (reLm ∘ s - reLm ∘ s') := funext fun i => by
    have := congrArg re (congrFun e i); simp [permutationTags] at this ⊢; linarith
  have e2 : a *ᵥ y = y' + (imLm ∘ s - imLm ∘ s') := funext fun i => by
    have := congrArg im (congrFun e i); simp [permutationTags] at this ⊢; linarith
  generalize reLm ∘ s - reLm ∘ s' = t, imLm ∘ s - imLm ∘ s' = u at *
  have hApply := harm.monoElt b.2.1 y (splitting_map ℝ D.w)
  rw [e1, e2] at hApply
  simp only [ad_mulVec_grading_vector (k := 0) h.1, ad_mulVec_grading_vector (k := 0) h'.1, ad_mulVec_grading_vector m', ad_add, add_mulVec, mulVec_add, mulVec_smul, ad_grade_two_two_eq_zero m' m, h'.2.2.2 t m] at hApply
  have hUZero : u = 0 := by simpa using hApply
  simp only [← mulVec_mulVec, e1, e2, hUZero, truncatedExpAd, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, mulVec_neg, ad_mulVec_grading_vector m,
    ad_grade_two_two_eq_zero m m, ad_mul_vec_antisymm t y', h'.2.2.2 t m, mulVec_zero]
  constructor <;> module
theorem size (h₀ : μ₀ ∈ periodPoints2 D) (q : μ ∈ hermitianDomain2 D μ₀) :
    ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖local_rules a *ᵥ μ‖) ^ N := by
  obtain ⟨y₀, v₀, s₀, h, hWitness, hs, rfl⟩ := h₀
  obtain ⟨y, m, v, b, s, d, rfl⟩ := (mem_hermitian_domain_iff_exists_period h hWitness hs).1 q
  have hy := tailComplementSum.is_integral_saturated m
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (compatibleForms_eventually_near (D := D) (y := y) fun u q => (hy.2.2.1.choose_spec u q).2)
  obtain ⟨ε, -, l⟩ := exists_coord_bound_by_discriminant (χ := χ) hy p
  have u := quadMatrix_det_isUnit (χ := χ) hy p
  let ρ := fun a : {a // IsAut2 D (periodPoint D y₀ v₀ s₀) a} => local_rules a.1 *ᵥ periodPoint D y v s
  have k : ∀ a, ∃ c c' : SquareMatrix n ℝ, (∀ i j, |c' i j| ≤ 1 + ε * gradedQuadraticForm D χ ((-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (jNumeratorPoly2 D ℂ *ᵥ ρ a)) (Pi.single j 1)) ∧
      c = (IntegralOverCoordinates D χ)⁻¹ * (c'ᵀ * IntegralOverCoordinates D χ) ∧ ∀ v' t, v' = ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (hMulBound6 D ℂ *ᵥ ρ a) →
        t = reLm ∘ s - reLm ∘ (BinaryPolynomial2 D ℂ *ᵥ ρ a) → a.1 = truncatedExpAd D v' * truncatedExpAd D (-t) * c * truncatedExpAd D (-v) ∧
          a.1⁻¹ = truncatedExpAd D v * c' * truncatedExpAd D t * truncatedExpAd D (-v') := fun a => by
    obtain ⟨y', m', v', b', s', d', e⟩ := (mem_hermitian_domain_iff_exists_period h hWitness hs).1 (isAut_mulVec_mem_domain a.2 q)
    obtain ⟨c0, c1, c2⟩ := period_projection_coordinates (tailComplementSum.is_integral_saturated m') b' d'
    have A := isAut_mul (isAut_expTrunc_grade_one h hWitness hs (neg_mem b')) (isAut_mul a.2 (isAut_expTrunc_grade_one h hWitness hs b))
    have T := sub_mem (comp_mem_real_grade reLm d) (comp_mem_real_grade reLm d')
    have C := isAut_mul (is_aut_of_mem_grade_two h hWitness hs T) A
    obtain ⟨w, z⟩ := diagonal_equalizer_stable hy (tailComplementSum.is_integral_saturated m') d d' A (by
      rw [of_real_matrix_mul, of_real_matrix_mul, ← mulVec_mulVec, ← mulVec_mulVec, truncated_exp_ad_mul_vec_period hy b d, e, eq_of_points (tailComplementSum.is_integral_saturated m') b' d'])
    generalize hc : truncatedExpAd D (reLm ∘ s - reLm ∘ s') * _ = c at C w z
    obtain ⟨c', hMulInv⟩ : ∃ c', c * c' = 1 := ⟨_, mul_nonsing_inv _ C.1.isUnit⟩
    obtain ⟨g1, g2⟩ := quadratic_form_and_matrix_invariant (χ := χ) hy C.2.1 hMulInv w C.2.2.1
    simp only [ρ, e, c0, c1, c2]
    refine ⟨c, c', fun i j => ?_, ?_, ?_⟩
    · have := l (c' *ᵥ Pi.single j 1) i
      rwa [← g1, z, mulVec_mulVec, hMulInv, one_mulVec, mulVec_single_one] at this
    · rw [show c'ᵀ * IntegralOverCoordinates D χ = IntegralOverCoordinates D χ * c by
        conv_lhs => rw [← g2, ← mul_assoc, ← mul_assoc, ← transpose_mul, hMulInv, transpose_one, one_mul], nonsing_inv_mul_cancel_left _ _ u]
    rintro v' _ rfl rfl
    have hInvMul := mul_eq_one_comm.1 hMulInv
    have hBInv := (expTrunc_aut_inverse_fixes_grade_two b).2.1
    have hBInvAux := (expTrunc_aut_inverse_fixes_grade_two b').2.1
    have hTInv := mul_eq_one_comm.1 (expTrunc_aut_inverse_fixes_grade_two T).2.1
    subst hc
    generalize truncatedExpAd D v = X, truncatedExpAd D (-v) = X', truncatedExpAd D v' = Y, truncatedExpAd D (-v') = Y', truncatedExpAd D (-(_ - _)) = Z', truncatedExpAd D (_ - _) = Z at hInvMul hBInv hBInvAux hTInv ⊢
    exact ⟨by linear_combination (norm := noncomm_ring) -(a.1 * hBInv) - hBInvAux * a.1 * X * X' - Y * hTInv * Y' * a.1 * X * X',
      inv_eq_left_inv (by linear_combination (norm := noncomm_ring) X * hInvMul * X' + hBInv - X * c' * Z * Y' * a.1 * hBInv)⟩
  choose c c' k1_2 k2 hLower8 using k
  have Y := ad_comp_mulVec_mem (D := D) ρ (-imLm) (jNumeratorPoly2 D ℂ)
  have V := expTrunc_mem_of_ad_mem ρ (ad_comp_mulVec_mem (D := D) ρ ((2 : ℝ) • reLm) (hMulBound6 D ℂ))
  have T := expTrunc_mem_of_ad_mem (D := D) ρ (x := fun a => reLm ∘ s - reLm ∘ (BinaryPolynomial2 D ℂ *ᵥ ρ a)) (by
    simp only [ad_sub]; exact sub_mem (const_matrix_mem ρ _) (ad_comp_mulVec_mem ρ _ _))
  have n1 : c' ∈ BoundedEntries ρ := fun i j => mem_of_abs_le_mem ρ (add_mem (one_mem _) (mul_mem (const_mem7 ρ ε) (add_mem (add_mem (add_mem (neg_mem (bilinear_entry_mem ρ
    (mul_mem (const_matrix_mem ρ _) (add_mem (one_mem _) ((BoundedEntries ρ).smul_mem (pow_mem Y 2) 2))) _ _)) (const_mem7 ρ _))
      (bilinear_entry_mem ρ (mul_mem (const_matrix_mem ρ _) Y) _ _)) (const_mem7 ρ _)))) fun a => k1_2 a i j
  have hCMem : c ∈ BoundedEntries ρ := (congrArg (· ∈ BoundedEntries ρ) (funext k2)).mpr
    (mul_mem (const_matrix_mem ρ _) (mul_mem (show (fun a => (c' a)ᵀ) ∈ BoundedEntries ρ from fun i j => n1 j i) (const_matrix_mem ρ _)))
  have hLeftMem := (congrArg (· ∈ BoundedEntries ρ) (funext fun a => (hLower8 a _ _ rfl rfl).1)).mpr (mul_mem (mul_mem (mul_mem V.1 T.2) hCMem) (const_matrix_mem ρ _))
  have hRightMem := (congrArg (· ∈ BoundedEntries ρ) (funext fun a => (hLower8 a _ _ rfl rfl).2)).mpr (mul_mem (mul_mem (mul_mem (const_matrix_mem ρ _) n1) T.1) V.2)
  have hAbsMem : ∀ f ∈ RepresentationData ρ, (fun a => |f a|) ∈ RepresentationData ρ := fun f h => h.imp fun _ h => h.imp fun _ h a => (abs_abs _).trans_le (h a)
  obtain ⟨C, N, z⟩ := finset_sum_mem2 ρ fun p : Fin n × Fin n => add_mem (hAbsMem _ (hLeftMem p.1 p.2)) (hAbsMem _ (hRightMem p.1 p.2))
  exact ⟨C, N, fun a m i j => (Finset.single_le_sum (f := fun p : Fin n × Fin n => |a p.1 p.2| + |a⁻¹ p.1 p.2|)
    (fun _ _ => by positivity) (Finset.mem_univ (i, j))).trans ((le_abs_self _).trans (z ⟨a, m⟩))⟩

def integralHull (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) : Subgroup (IntGL n) where
  carrier := {γ | IsAut2 D μ₀ (hgZero2 ℝ γ)}
  mul_mem' a b := (congrArg (IsAut2 D μ₀) (cast_integral_matrix_mul _ _)).mpr (isAut_mul a b)
  one_mem' := (congrArg (IsAut2 D μ₀) cast_integral_matrix_one).mpr isAut_one
  inv_mem' a := (congrArg (IsAut2 D μ₀) (inv_eq_right_inv (cast_integral_matrix_inv_products _).1)).mp (inv9 a)
theorem arithmetic_iff_finite_index_in_hull {Γ : Subgroup (IntGL n)} : IsArithmeticSubgroup D μ₀ Γ ↔ Γ ≤ integralHull D μ₀ ∧ (Γ.subgroupOf (integralHull D μ₀)).FiniteIndex :=
  and_congr_right fun l => ⟨fun ⟨T, f, h⟩ => by
    have := (f.preimage (integralHull D μ₀).subtype_injective.injOn).to_subtype
    have : Finite (integralHull D μ₀ ⧸ Γ.subgroupOf (integralHull D μ₀)) := .of_surjective
      (fun t : (integralHull D μ₀).subtype ⁻¹' T => QuotientGroup.mk t.1) fun q => QuotientGroup.induction_on q fun γ => by
        obtain ⟨t, a, b⟩ := h γ γ.2
        exact ⟨⟨⟨t, by simpa using (integralHull D μ₀).mul_mem γ.2 ((integralHull D μ₀).inv_mem (l _ b))⟩, a⟩, QuotientGroup.eq.2 b⟩
    exact Subgroup.finiteIndex_of_finite_quotient,
  fun _ => ⟨range fun q : integralHull D μ₀ ⧸ Γ.subgroupOf (integralHull D μ₀) => q.out.1, finite_range _, fun γ m =>
    ⟨_, ⟨QuotientGroup.mk ⟨γ, m⟩, rfl⟩, (QuotientGroup.eq (s := Γ.subgroupOf (integralHull D μ₀))).1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨γ, m⟩))⟩⟩⟩
theorem isAut_unipotent_real : domainAutomorphismProperties := fun _ D μ₀ h₀ => by
  refine ⟨fun _ _ a b => ⟨isAut_mul a b, inv9 a⟩, fun μ q => ⟨fun s m => ?_, exists_aut_and_grade_two_of_mem_domain h₀ q, size h₀ q⟩, fun Γ Γ' a b => ?_⟩
  · obtain ⟨y₀, v₀, s₀, h, hWitness, hs, rfl⟩ := h₀
    exact one_add_ad_preserves_hermitian_domain h hWitness hs m q
  obtain ⟨-, a⟩ := arithmetic_iff_finite_index_in_hull.1 a
  obtain ⟨-, b⟩ := arithmetic_iff_finite_index_in_hull.1 b
  refine ⟨(Γ.subgroupOf (integralHull D μ₀) ⊓ Γ'.subgroupOf (integralHull D μ₀)).normalCore.map (integralHull D μ₀).subtype, ?_,
    arithmetic_iff_finite_index_in_hull.2 ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨γ, m, rfl⟩
    exact (Γ.subgroupOf (integralHull D μ₀) ⊓ Γ'.subgroupOf (integralHull D μ₀)).normalCore_le m
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (integralHull D μ₀).subtype_injective]
    infer_instance
  · rintro γ m _ ⟨s, q, rfl⟩
    exact ⟨_, (Subgroup.normalCore_normal _).conj_mem s q ⟨γ, m⟩, rfl⟩
end MixedShimura3.S
