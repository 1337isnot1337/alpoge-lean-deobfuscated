/- Reading edition
Develops the graded Lie algebra calculus for a period domain, including complexification
of ad matrices, truncated exponentials, an explicit parametrisation of domain points, and
the group of domain-preserving automorphisms with its basic closure properties.
-/

import P.Shimura.S.SiegelCoordinateEmbeddingOfPeriodDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.S
open Matrix Complex PureShimura2 PureShimura2.L Set
open MixedShimura2 (local_rules)
open NormedSpace (exp)
variable {n k : ℕ} {D : ActionCompatibilityData n} {y y₀ v v' v₀ t Y : Vec2 n ℝ} {s s' s₀ μ μ₀ : Vec2 n ℂ} {a a' b : SquareMatrix n ℝ}

section
variable {R : Type} [Field R] [CharZero R] {x z : Vec2 n R}
theorem eq_of_mulVec_eq_on_grades {M N : SquareMatrix n R} (h : ∀ j, ∀ u ∈ G D R j, M *ᵥ u = N *ᵥ u) : M = N := matrix_ext_of_mul_vec fun u => by
  rw [← exists_scaled_trace_projection (D := D) u, mulVec_add, mulVec_add, mulVec_add, mulVec_add, h _ _ (proj_zero_mul_vec_mem_grade_zero u), h _ _ (proj_one_mul_vec_mem_grade_one u), h _ _ (rho_inv_mul_rho u)]
theorem ad_cube_nilpotent_of_eigen_neg_I (h : x ∈ G D R (k + 1)) : ad D.L R x ^ 3 = 0 := eq_of_mulVec_eq_on_grades (D := D) fun j u m => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact eq_zero_of_mem_grade_add_three (D := D) (k := 3 * k + j) (by rw [show 3 * k + j + 3 = k + 1 + (k + 1 + (k + 1 + j)) by ring]; exact ad_mem_grade_add h (ad_mem_grade_add h (ad_mem_grade_add h m)))
theorem ad_mul_ad_eq_zero_of_mem_grade_two (h : x ∈ G D R 2) (h' : z ∈ G D R 2) : ad D.L R x * ad D.L R z = 0 := eq_of_mulVec_eq_on_grades (D := D) fun j u m => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact eq_zero_of_mem_grade_add_three (D := D) (k := j + 1) (by rw [show j + 1 + 3 = 2 + (2 + j) by ring]; exact ad_mem_grade_add h (ad_mem_grade_add h' m))
theorem ad_mem_grade (h : x ∈ G D R 0) (h' : z ∈ G D R k) : ad D.L R x *ᵥ z ∈ G D R k := by simpa using ad_mem_grade_add h h'
theorem ad_mem_grade_two2 (h : x ∈ G D R 1) (h' : z ∈ G D R 1) : ad D.L R x *ᵥ z ∈ G D R 2 := ad_mem_grade_add (j := 1) (k := 1) h h'
theorem killing_mulVec_pos_grade_eq_zero (h : x ∈ G D R (k + 1)) : killingMatrix2 D.L R *ᵥ x = 0 := by
  have := congrArg (· *ᵥ x) (exists_parity_vector (D := D) (R := R))
  simp only [← mulVec_mulVec, mem_grade_iff2.1 h, mulVec_smul, zero_mulVec, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
end
theorem complexify_mulVec3 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Vec2 n ℝ) : local_rules A *ᵥ permutationTags x = permutationTags (A *ᵥ x) := (complexify_mulVec2 A x).symm
theorem complexify_ad2 (x : Vec2 n ℝ) : local_rules (ad D.L ℝ x) = ad D.L ℂ (permutationTags x) := (ad_complexify x).symm
theorem ad_complexify_mulVec (x u : Vec2 n ℝ) : ad D.L ℂ (permutationTags x) *ᵥ permutationTags u = permutationTags (ad D.L ℝ x *ᵥ u) := by rw [← complexify_ad2, complexify_mulVec3]
theorem complexify_weight_cast : permutationTags (splitting_map ℝ D.w) = splitting_map ℂ D.w := ringHom_comp_ratCastVec ofRealHom _
theorem complexify_one : local_rules (1 : SquareMatrix n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem comp_complexify_mulVec {m : ℕ} (f : ℂ →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Vec2 n ℂ) : f ∘ (local_rules A *ᵥ x) = A *ᵥ (f ∘ x) :=
  funext fun i => by simp [local_rules, mulVec, dotProduct, ← real_smul]
theorem comp_mem_real_grade (f : ℂ →ₗ[ℝ] ℝ) (h : s ∈ G D ℂ k) : f ∘ s ∈ G D ℝ k := by
  rw [mem_grade_iff2, ← comp_complexify_mulVec, show local_rules (W D ℝ) = W D ℂ from mapMatrix_grading ofRealHom, mem_grade_iff2.1 h]
  exact funext fun i => by simpa using f.map_smul (k : ℝ) (s i)
theorem eq_re_add_i_smul_im (x : Vec2 n ℂ) : x = permutationTags (reLm ∘ x) + I • permutationTags (imLm ∘ x) := funext fun i => by simp [permutationTags, mul_comm I]
theorem hasHomRep_iff_complexify : harm D.L a ↔ harm D.L (local_rules a) := ⟨fun h x => by
    have : ∀ u, local_rules a * ad D.L ℂ (permutationTags u) = ad D.L ℂ (local_rules a *ᵥ permutationTags u) * local_rules a := fun u => by rw [complexify_mulVec3, ← complexify_ad2, ← complexify_ad2, ← of_real_matrix_mul, h, of_real_matrix_mul]
    rw [eq_re_add_i_smul_im x, mulVec_add, mulVec_smul, ad_add, ad_add, ad_smul, ad_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this, this],
  fun h x => complexify_injective2 (by rw [of_real_matrix_mul, of_real_matrix_mul, complexify_ad2, complexify_ad2, h, complexify_mulVec3])⟩
theorem hFixC (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (h : s ∈ G D ℂ 2) : local_rules a *ᵥ s = s := by
  rw [eq_re_add_i_smul_im s, mulVec_add, mulVec_smul, complexify_mulVec3, complexify_mulVec3, f _ (comp_mem_real_grade _ h), f _ (comp_mem_real_grade _ h)]
def truncatedExpAd (D : ActionCompatibilityData n) (v : Vec2 n ℝ) : SquareMatrix n ℝ := 1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2
theorem complexify_expTrunc (v : Vec2 n ℝ) : local_rules (truncatedExpAd D v) = e2 D (permutationTags v) := by
  change ofRealHom.mapMatrix _ = _
  rw [truncatedExpAd, map_add, map_add, map_one, mapMatrix_inv_two_smul, map_pow, e2, ad_complexify]; rfl
theorem e2_aut_and_inverse_of_ad_cube_zero (h : ad D.L ℂ s ^ 3 = 0) : harm D.L (e2 D s) ∧ e2 D s * e2 D (-s) = 1 := ⟨isAut_exp_of_ad_cube_zero h, by rw [e2, e2, ad_neg]; exact truncExp_mul_truncExp_neg h⟩
theorem complexify_neg2 (v : Vec2 n ℝ) : permutationTags (-v) = -permutationTags v := map_neg (complexifyLinear n) v
theorem complexify_zero2 : permutationTags (0 : Vec2 n ℝ) = 0 := map_zero (complexifyLinear n)
theorem expTrunc_aut_inverse_fixes_grade_two (h : v ∈ G D ℝ (k + 1)) : harm D.L (truncatedExpAd D v) ∧ truncatedExpAd D v * truncatedExpAd D (-v) = 1 ∧ ∀ s ∈ G D ℝ 2, truncatedExpAd D v *ᵥ s = s :=
  ⟨hasHomRep_iff_complexify.2 (complexify_expTrunc (D := D) v ▸ (e2_aut_and_inverse_of_ad_cube_zero (ad_cube_nilpotent_of_eigen_neg_I (of_real_mem_grade h))).1), complexify_injective2 (by rw [of_real_matrix_mul, complexify_expTrunc, complexify_expTrunc, complexify_neg2, (e2_aut_and_inverse_of_ad_cube_zero (ad_cube_nilpotent_of_eigen_neg_I (of_real_mem_grade h))).2, complexify_one]),
    fun s m => by simp [truncatedExpAd, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, eq_zero_of_mem_grade_add_three (show _ ∈ G D ℝ (k + 3) from ad_mem_grade_add (k := 2) h m)]⟩
theorem e2_grade_two_eq_one_add_ad (h : s ∈ G D ℂ 2) : e2 D s = 1 + ad D.L ℂ s := by rw [e2, pow_two, ad_mul_ad_eq_zero_of_mem_grade_two h h, smul_zero, add_zero]
def m₀ (D : ActionCompatibilityData n) (y : Vec2 n ℝ) : Vec2 n ℂ := -I • permutationTags y - (2 : ℂ)⁻¹ • splitting_map ℂ D.w
theorem liftPair_eq_mulVec_basePoint (y v : Vec2 n ℝ) (s : Vec2 n ℂ) : periodPoint D y v s = (1 + ad D.L ℂ s) *ᵥ e2 D (permutationTags v) *ᵥ m₀ D y := by
  rw [mulVec_mulVec, ← complexify_expTrunc]
  exact congrArg (((1 + ad D.L ℂ s) * local_rules (truncatedExpAd D v)) *ᵥ ·) (funext fun i => by simp [m₀, permutationTags, splitting_map, div_eq_inv_mul])
theorem liftPair_expansion (h : IsHodgeGenerator D y) (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : periodPoint D y v s = m₀ D y + (I • ad D.L ℂ (permutationTags y) *ᵥ permutationTags v + (2 : ℂ)⁻¹ • permutationTags v) +
    ((I / 2) • ad D.L ℂ (permutationTags v) *ᵥ ad D.L ℂ (permutationTags y) *ᵥ permutationTags v + s) := by
  obtain ⟨a, b, c⟩ := liftPair_coordinate_components h hWitness hs
  rw [m₀, ← a, ← b, ← c, exists_scaled_trace_projection]
theorem liftPair_zero_eq (h : IsHodgeGenerator D y) (hs : s ∈ G D ℂ 2) : periodPoint D y 0 s = m₀ D y + s := by simp [liftPair_expansion h (zero_mem _) hs, complexify_zero2]
theorem one_add_ad_mulVec_liftPair (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) : (1 + ad D.L ℂ s') *ᵥ periodPoint D y v s = periodPoint D y v (s' + s) := by
  rw [liftPair_eq_mulVec_basePoint, liftPair_eq_mulVec_basePoint, mulVec_mulVec, add_mul, mul_add, mul_add, ad_mul_ad_eq_zero_of_mem_grade_two hs' hs, ad_add]
  congr 1; noncomm_ring
theorem e2_mulVec_liftPair (h : IsHodgeGenerator D y) (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (hv' : v' ∈ G D ℝ 1) :
    e2 D (permutationTags v') *ᵥ periodPoint D y v s = periodPoint D y (v' + v) (s + (2 : ℂ)⁻¹ • ad D.L ℂ (permutationTags v') *ᵥ permutationTags v) := by
  have a := of_real_mem_grade (k := 0) h.1
  have b := of_real_mem_grade hWitness
  have c := of_real_mem_grade hv'
  have j := (base_scale_input _ _ _).symm.trans (ad_mulVec_of_grade_two (normalizedDeviationSum h) (permutationTags y) (ad_mem_grade_two2 c b))
  rw [complex_degree_eq_zero_of_base_point h, ad_mul_vec_antisymm (_ *ᵥ _)] at j
  rw [liftPair_expansion h hWitness hs, liftPair_expansion h (add_mem hv' hWitness) (add_mem hs (Submodule.smul_mem _ _ (ad_mem_grade_two2 c b))), show permutationTags (v' + v) = permutationTags v' + permutationTags v from
    map_add (complexifyLinear n) _ _]
  simp only [e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, ad_mulVec_grading_vector c,
    ad_mul_vec_antisymm (permutationTags v') (permutationTags y), ad_mulVec_self, ad_add, ad_mulVec_eq_zero c hs, ad_mulVec_eq_zero c (ad_mem_grade_two2 b (ad_mem_grade a b)), ad_mulVec_eq_zero c (ad_mem_grade_two2 c (ad_mem_grade a b)), ad_mulVec_eq_zero c (ad_mem_grade_two2 c b), mulVec_zero]
  linear_combination (norm := module) (I / 2) • j
theorem complexify_mulVec_liftPair_equivariant (ha : harm D.L a) (w : a *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (hs : s ∈ G D ℂ 2) :
    local_rules a *ᵥ periodPoint D y v s = periodPoint D (a *ᵥ y) (a *ᵥ v) s := by
  simp only [liftPair_eq_mulVec_basePoint, e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add (local_rules a), mulVec_sub (local_rules a),
    mulVec_smul (local_rules a), (hasHomRep_iff_complexify.1 ha).monoElt, ← complexify_weight_cast, complexify_mulVec3, w, hFixC f hs]
theorem mul_vec_mem_grade_of_fix_weight (ha : harm D.L a) (w : a *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w) (m : v ∈ G D ℝ k) : a *ᵥ v ∈ G D ℝ k := by
  rw [mem_grade_iff2, ← mulVec_smul, ← mem_grade_iff2.1 m, W, ha.monoElt, w]
theorem isAut_of_preserves_domain (ha : harm D.L a) (e : a * a' = 1) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (m : ∀ μ ∈ hermitianDomain2 D μ₀, local_rules a *ᵥ μ ∈ hermitianDomain2 D μ₀)
    (m' : ∀ μ ∈ hermitianDomain2 D μ₀, local_rules a' *ᵥ μ ∈ hermitianDomain2 D μ₀) : IsAut2 D μ₀ a :=
  ⟨(isUnit_det_of_right_inverse e).ne_zero, ha, f, (image_subset_iff.2 m).antisymm fun μ q =>
    ⟨_, m' μ q, show local_rules a *ᵥ _ = μ by rw [mulVec_mulVec, ← of_real_matrix_mul, e, complexify_one, one_mulVec]⟩⟩
theorem isAut_mulVec_mem_domain (h : IsAut2 D μ₀ a) (m : μ ∈ hermitianDomain2 D μ₀) : local_rules a *ᵥ μ ∈ hermitianDomain2 D μ₀ := h.2.2.2.le ⟨μ, m, rfl⟩
theorem inv9 (h : IsAut2 D μ₀ a) : IsAut2 D μ₀ a⁻¹ := by
  have e := nonsing_inv_mul a h.1.isUnit
  refine isAut_of_preserves_domain (harm.inv2 h.2.1 (mul_eq_one_comm.1 e)) e (fun s m => ?_) (fun μ q => ?_) fun _ => isAut_mulVec_mem_domain h
  · conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, e, one_mulVec]
  · obtain ⟨ν, q, rfl⟩ := h.2.2.2.ge q
    change local_rules _ *ᵥ local_rules a *ᵥ ν ∈ _
    rwa [mulVec_mulVec, ← of_real_matrix_mul, e, complexify_one, one_mulVec]
theorem isAut_mul (h : IsAut2 D μ₀ a) (h' : IsAut2 D μ₀ b) : IsAut2 D μ₀ (a * b) :=
  isAut_of_preserves_domain (a' := b⁻¹ * a⁻¹) (harm.mul h.2.1 h'.2.1) (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ h'.1.isUnit, mul_nonsing_inv _ h.1.isUnit])
    (fun s m => by rw [← mulVec_mulVec, h'.2.2.1 s m, h.2.2.1 s m]) (fun μ q => by rw [of_real_matrix_mul, ← mulVec_mulVec]; exact isAut_mulVec_mem_domain h (isAut_mulVec_mem_domain h' q))
    fun μ q => by rw [of_real_matrix_mul, ← mulVec_mulVec]; exact isAut_mulVec_mem_domain (inv9 h') (isAut_mulVec_mem_domain (inv9 h) q)
theorem isAut_one : IsAut2 D μ₀ 1 :=
  isAut_of_preserves_domain (fun _ => by simp) (mul_one 1) (fun _ _ => one_mulVec _) (by simp [complexify_one]) (by simp [complexify_one])
theorem exp_ad_fixes_weight_and_grade_two (w : IsWeightNormalized D) (hMemZero : Y ∈ G D ℝ 0) (hSlotZero2 : slotDegree D ℝ Y = 0) :
    exp (ad D.L ℝ Y) *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w ∧ ∀ s ∈ G D ℝ 2, exp (ad D.L ℝ Y) *ᵥ s = s :=
  ⟨exp_mulVec_of_mulVec_eq_zero (by rw [ad_mulVec_grading_vector hMemZero]; simp), fun s m => exp_mulVec_of_mulVec_eq_zero (by rw [ad_mulVec_of_grade_two w _ m, hSlotZero2]; simp)⟩
theorem exp_ad_preserves_component (hMemZero : Y ∈ G D ℝ 0) (hSlotZero2 : slotDegree D ℝ Y = 0) (m : y ∈ tailComplementSum D y₀) : exp (ad D.L ℝ Y) *ᵥ y ∈ tailComplementSum D y₀ := by
  rw [tailComplementSum, connectedComponentIn_eq m]
  refine (isPreconnected_range ((continuous_exp_smul_const (ad D.L ℝ Y)).matrix_mulVec (continuous_const (y := y)))).subset_connectedComponentIn
    ⟨0, by simp⟩ (range_subset_iff.2 fun t => ?_) ⟨1, by simp⟩
  have := exp_ad_fixes_weight_and_grade_two (normalizedDeviationSum (tailComplementSum.is_integral_saturated m)) ((G D ℝ 0).smul_mem t hMemZero) (by rw [slotDegree, smul_dotProduct, ← slotDegree, hSlotZero2, smul_zero])
  exact ad_smul (L := D.L) t Y ▸ (sigma_equivariant (exp_ad_intertwines_ad _) (exp_mul_exp_neg _) this.1 this.2 (tailComplementSum.is_integral_saturated m)).1
theorem exists_exp_ad_of_mem_component (h : IsHodgeGenerator D y₀) (m : y ∈ tailComplementSum D y₀) : ∃ Y ∈ G D ℝ 0, slotDegree D ℝ Y = 0 ∧ y = exp (ad D.L ℝ Y) *ᵥ y₀ := by
  obtain ⟨k, L', α, β, A⟩ := exists_integral_adjoints D
  obtain ⟨Z, -, -, e⟩ := (cayley_param_bijection k L' _ (A.periodPoints2 h)).2.2.2.2.2.1 _ (A.maps_to_hermitian_domain h m)
  obtain ⟨Y, hMemZero, hSlotZero2, rfl⟩ : ∃ Y ∈ G D ℝ 0, slotDegree D ℝ Y = 0 ∧ hqMem3 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.beta_mulVec_mem_grade_zero Z) ((G D ℝ 0).smul_mem _ w0),
    by rw [weight_eq_killing_quotient, traceOrthogonal (normalizedDeviationSum h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.annihilates_weight_vector, A.alpha_beta_mulVec, smul_zero, sub_zero]⟩
  exact ⟨Y, hMemZero, hSlotZero2, (A.bij_on_hermitian_domain h).injOn m (exp_ad_preserves_component hMemZero hSlotZero2 (mem_connectedComponentIn h))
    (e.trans (by rw [mulVec_mulVec, mulVec_mulVec, LT.A.mul_exp_of_intertwine (A.cast_mul_ad Y)]))⟩
section
variable (h : IsHodgeGenerator D y₀) (hWitness : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2)
include h hWitness hs
theorem one_add_ad_preserves_hermitian_domain (m : s ∈ G D ℂ 2) (q : μ ∈ hermitianDomain2 D (periodPoint D y₀ v₀ s₀)) : (1 + ad D.L ℂ s) *ᵥ μ ∈ hermitianDomain2 D (periodPoint D y₀ v₀ s₀) := by
  obtain ⟨y, a, v, b, s', c, rfl⟩ := (mem_hermitian_domain_iff_exists_period h hWitness hs).1 q
  exact (mem_hermitian_domain_iff_exists_period h hWitness hs).2 ⟨y, a, v, b, _, add_mem m c, one_add_ad_mulVec_liftPair c m⟩
theorem isAut_expTrunc_grade_one (m : v ∈ G D ℝ 1) : IsAut2 D (periodPoint D y₀ v₀ s₀) (truncatedExpAd D v) := by
  have : ∀ v ∈ G D ℝ 1, ∀ μ ∈ hermitianDomain2 D (periodPoint D y₀ v₀ s₀), local_rules (truncatedExpAd D v) *ᵥ μ ∈ hermitianDomain2 D (periodPoint D y₀ v₀ s₀) := fun v m μ q => by
    obtain ⟨y, a, u, b, s, c, rfl⟩ := (mem_hermitian_domain_iff_exists_period h hWitness hs).1 q
    exact (mem_hermitian_domain_iff_exists_period h hWitness hs).2 ⟨y, a, _, add_mem m b, _, add_mem c (Submodule.smul_mem _ _ (ad_mem_grade_two2 (of_real_mem_grade m) (of_real_mem_grade b))),
      by rw [complexify_expTrunc, e2_mulVec_liftPair (tailComplementSum.is_integral_saturated a) b c m]⟩
  exact isAut_of_preserves_domain (expTrunc_aut_inverse_fixes_grade_two m).1 (expTrunc_aut_inverse_fixes_grade_two m).2.1 (expTrunc_aut_inverse_fixes_grade_two m).2.2 (this _ m) (this _ (neg_mem m))
theorem is_aut_of_mem_grade_two (m : t ∈ G D ℝ 2) : IsAut2 D (periodPoint D y₀ v₀ s₀) (truncatedExpAd D t) :=
  isAut_of_preserves_domain (expTrunc_aut_inverse_fixes_grade_two m).1 (expTrunc_aut_inverse_fixes_grade_two m).2.1 (expTrunc_aut_inverse_fixes_grade_two m).2.2 (fun _ q => by rw [complexify_expTrunc, e2_grade_two_eq_one_add_ad (of_real_mem_grade m)]; exact one_add_ad_preserves_hermitian_domain h hWitness hs (of_real_mem_grade m) q)
    fun _ q => by rw [complexify_expTrunc, e2_grade_two_eq_one_add_ad (of_real_mem_grade (neg_mem m))]; exact one_add_ad_preserves_hermitian_domain h hWitness hs (of_real_mem_grade (neg_mem m)) q
theorem is_aut_exp_ad_of_grade_zero (hMemZero : Y ∈ G D ℝ 0) (hSlotZero2 : slotDegree D ℝ Y = 0) : IsAut2 D (periodPoint D y₀ v₀ s₀) (exp (ad D.L ℝ Y)) := by
  have : ∀ Y ∈ G D ℝ 0, slotDegree D ℝ Y = 0 → ∀ μ ∈ hermitianDomain2 D (periodPoint D y₀ v₀ s₀), local_rules (exp (ad D.L ℝ Y)) *ᵥ μ ∈ hermitianDomain2 D (periodPoint D y₀ v₀ s₀) :=
    fun Y hMemZero hSlotZero2 μ q => by
      obtain ⟨y, a, u, b, s, c, rfl⟩ := (mem_hermitian_domain_iff_exists_period h hWitness hs).1 q
      have := exp_ad_fixes_weight_and_grade_two (normalizedDeviationSum h) hMemZero hSlotZero2
      exact (mem_hermitian_domain_iff_exists_period h hWitness hs).2 ⟨_, exp_ad_preserves_component hMemZero hSlotZero2 a, _, mul_vec_mem_grade_of_fix_weight (exp_ad_intertwines_ad _) this.1 b, s, c, complexify_mulVec_liftPair_equivariant (exp_ad_intertwines_ad _) this.1 this.2 c⟩
  exact isAut_of_preserves_domain (exp_ad_intertwines_ad _) (exp_mul_exp_neg _) (exp_ad_fixes_weight_and_grade_two (normalizedDeviationSum h) hMemZero hSlotZero2).2 (this Y hMemZero hSlotZero2)
    (ad_neg (L := D.L) Y ▸ this _ (neg_mem hMemZero) (by rw [slotDegree, neg_dotProduct, ← slotDegree, hSlotZero2, neg_zero]))
end
theorem truncated_exp_ad_mul_vec_period (h : IsHodgeGenerator D y) (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : local_rules (truncatedExpAd D v) *ᵥ periodPoint D y 0 s = periodPoint D y v s := by
  rw [complexify_expTrunc, e2_mulVec_liftPair h (zero_mem _) hs hWitness]; simp [complexify_zero2]
theorem eq_of_points (h : IsHodgeGenerator D y) (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : local_rules (truncatedExpAd D (-v)) *ᵥ periodPoint D y v s = periodPoint D y 0 s := by
  rw [← truncated_exp_ad_mul_vec_period h hWitness hs, mulVec_mulVec, ← of_real_matrix_mul, mul_eq_one_comm.1 (expTrunc_aut_inverse_fixes_grade_two hWitness).2.1, complexify_one, one_mulVec]
theorem exists_aut_and_grade_two_of_mem_domain (h₀ : μ₀ ∈ periodPoints2 D) (q : μ ∈ hermitianDomain2 D μ₀) :
    ∃ a s, IsAut2 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ μ = (local_rules a * (1 + ad D.L ℂ s)) *ᵥ μ₀ := by
  obtain ⟨y₀, v₀, s₀, h, hWitness, hs, rfl⟩ := h₀
  obtain ⟨y, a, v, b, s, c, rfl⟩ := (mem_hermitian_domain_iff_exists_period h hWitness hs).1 q
  obtain ⟨Y, hMemZero, hSlotZero2, rfl⟩ := exists_exp_ad_of_mem_component h a
  have m : s - s₀ ∈ G D ℂ 2 := sub_mem c hs
  have := exp_ad_fixes_weight_and_grade_two (normalizedDeviationSum h) hMemZero hSlotZero2
  refine ⟨_, s - s₀, isAut_mul (isAut_expTrunc_grade_one h hWitness hs b) (isAut_mul (is_aut_exp_ad_of_grade_zero h hWitness hs hMemZero hSlotZero2) (isAut_expTrunc_grade_one h hWitness hs (neg_mem (s := G D ℝ 1) hWitness))), m, ?_⟩
  change _ = _ *ᵥ periodPoint D y₀ v₀ s₀
  rw [← mulVec_mulVec, one_add_ad_mulVec_liftPair hs m, sub_add_cancel, of_real_matrix_mul, of_real_matrix_mul, ← mulVec_mulVec, ← mulVec_mulVec, eq_of_points h hWitness c,
    complexify_mulVec_liftPair_equivariant (exp_ad_intertwines_ad _) this.1 this.2 c, mulVec_zero, truncated_exp_ad_mul_vec_period (tailComplementSum.is_integral_saturated a) b c]
end MixedShimura3.S
