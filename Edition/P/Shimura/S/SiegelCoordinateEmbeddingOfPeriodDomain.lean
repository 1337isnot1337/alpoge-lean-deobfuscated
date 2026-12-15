/- Reading edition
Relates base points, compatible forms and the explicit domain parametrisation to Siegel
space coordinates, proving block decomposition identities and injectivity results that
assemble into an embedding of the period domain into Siegel data.
-/

import P.Shimura.S.SymplecticRepresentationOfGrading
import P.Shimura.M.MixedShimuraInputPackages

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.S
open Matrix Complex PureShimura2 PureShimura2.L Set Filter Topology
open Siegel2 (SymplecticIndex MatrixFamily IsInfinitesimallySymplectic siegelProof hcLe2 coefficientNorm2)
open MixedShimura2 (toSubmodule2 scaledBoxBudget LieBlockAlgebraStatement MixedCoordinateStatement ComplexStructureEquivariance local_rules tau2 lowerUnit hSignSq siegelBlockMatrices)
variable {n m g r : ℕ} {D : ActionCompatibilityData n} {y y₀ v v₀ : Vec2 n ℝ} {s s₀ μ : Vec2 n ℂ}

theorem degree_eq_zero_of_base_point (h : IsHodgeGenerator D y) : slotDegree D ℝ y = 0 := by_contra fun c => by
  have a : ∀ s ∈ G D ℝ 2, s = 0 := fun s q =>
    (smul_eq_zero.1 ((ad_mulVec_of_grade_two (normalizedDeviationSum h) y q).symm.trans (h.2.2.2 s q))).resolve_left (mul_ne_zero two_ne_zero c)
  have b : ∀ v ∈ G D ℝ 1, v = 0 := fun v q => by_contra fun z => by
    simpa [a _ (ad_mem_grade_add q (ad_mem_grade_add (j := 0) h.1 q)), -mulVec_mulVec] using (h.2.2.1.choose_spec v q).2 z
  have e : W D ℝ = 0 := matrix_ext_of_mul_vec fun u => by rw [← exists_scaled_trace_projection (D := D) u, a _ (rho_inv_mul_rho u), b _ (proj_one_mul_vec_mem_grade_one u), add_zero, add_zero, mem_grade_iff2.1 (proj_zero_mul_vec_mem_grade_zero u)]; simp
  exact c (by rw [weight_eq_killing_quotient, killing_eq_trace_ad_mul y, ← W, e]; simp)
theorem complex_degree_eq_zero_of_base_point (h : IsHodgeGenerator D y) : slotDegree D ℂ (permutationTags y) = 0 := (ringHom_slotDegree ofRealHom y).symm.trans (by rw [degree_eq_zero_of_base_point h, map_zero])
theorem of_real_mem_grade {k : ℕ} (h : v ∈ G D ℝ k) : permutationTags v ∈ G D ℂ k := map_mem_grade ofRealHom h
theorem compatibleForms_eventually_near (h : ArithmeticCompatibleForms D y v) : ∀ᶠ χ in 𝓝 v, ArithmeticCompatibleForms D y χ := by
  have := ((isCompact_sphere (0 : Vec2 n ℝ) 1).inter_right (G D ℝ 1).closed_of_finiteDimensional).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun χ u => 0 < χ ⬝ᵥ ad D.L ℝ u *ᵥ ad D.L ℝ y *ᵥ u) fun u q => continuous_const.continuousAt.eventually_lt
      (continuous_fst.dotProduct (((adLinear D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).matrix_mulVec
        (continuous_const.matrix_mulVec continuous_snd))).continuousAt (h u q.2 (by rintro rfl; simpa using q.1))
  refine this.mono fun χ a u q z => ?_
  have p := norm_pos_iff.2 z
  have := a (‖u‖⁻¹ • u) ⟨by simp [norm_smul, p.ne'], (G D ℝ 1).smul_mem _ q⟩
  rw [ad_smul, smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
def SeparatedByPoints (D : ActionCompatibilityData n) (χ : Fin r → Vec2 n ℚ) : Prop := (r = 0 ∧ D.w = 0) ∨ (r ≠ 0 ∧ slotDegree D ℚ D.w = 1 ∧
  ∃ N : ℕ, ∀ i, ∃ j j', ∀ x : Vec2 n ℚ, x i = N * (2 * (2 * χ j ⬝ᵥ x) - 2 * (2 * χ j' ⬝ᵥ x)))
theorem ratIndicator (h : IsHodgeGenerator D y) : ∃ (r : ℕ) (χ : Fin r → Vec2 n ℚ), (∀ j, ArithmeticCompatibleForms D y (splitting_map ℝ (χ j))) ∧ SeparatedByPoints D χ := by
  obtain w | w := normalizedDeviationSum h
  · exact ⟨0, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩⟩
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (compatibleForms_eventually_near (D := D) (y := y) fun u q => (h.2.2.1.choose_spec u q).2)
  obtain ⟨N, q⟩ := (eventually_all.2 fun i : Fin n => (show Tendsto (fun N : ℕ => splitting_map ℝ χ + (1 / ((N : ℝ) + 1)) • Pi.single i 4⁻¹)
    atTop (𝓝 (splitting_map ℝ χ)) by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Pi.single i 4⁻¹ : Vec2 n ℝ)).const_add (splitting_map ℝ χ)).eventually
      (compatibleForms_eventually_near p)).exists
  refine ⟨n + 1, Fin.cons χ fun i => χ + (1 / ((N : ℚ) + 1)) • Pi.single i 4⁻¹, Fin.cases p fun i => ?_,
    .inr ⟨n.succ_ne_zero, w, N + 1, fun i => ⟨i.succ, 0, fun x => ?_⟩⟩⟩
  · convert q i using 1
    funext j
    by_cases e : j = i <;> simp [splitting_map, e]
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    push_cast; field_simp; ring

def periodPoint (D : ActionCompatibilityData n) (y v : Vec2 n ℝ) (s : Vec2 n ℂ) : Vec2 n ℂ :=
  ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ fun i => -I * y i - D.w i / 2
theorem liftPair_coordinate_components (h : IsHodgeGenerator D y) (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) :
    jNumeratorPoly2 D ℂ *ᵥ periodPoint D y v s = -I • permutationTags y - (2 : ℂ)⁻¹ • splitting_map ℂ D.w ∧
    hMulBound6 D ℂ *ᵥ periodPoint D y v s = I • ad D.L ℂ (permutationTags y) *ᵥ permutationTags v + (2 : ℂ)⁻¹ • permutationTags v ∧
    BinaryPolynomial2 D ℂ *ᵥ periodPoint D y v s = (I / 2) • ad D.L ℂ (permutationTags v) *ᵥ ad D.L ℂ (permutationTags y) *ᵥ permutationTags v + s := by
  have a := of_real_mem_grade (k := 0) h.1
  have b := of_real_mem_grade hWitness
  have c : _ ∈ G D ℂ 1 := ad_mem_grade_add (j := 0) (k := 1) a b
  have d : _ ∈ G D ℂ 2 := ad_mem_grade_add (j := 1) (k := 1) b c
  have := uniqueness_of_components (sub_mem (Submodule.smul_mem _ (-I) a) (Submodule.smul_mem _ (2 : ℂ)⁻¹ w0)) (add_mem (Submodule.smul_mem _ I c)
    (Submodule.smul_mem _ (2 : ℂ)⁻¹ b)) (add_mem (Submodule.smul_mem _ (I / 2) d) hs)
  refine (congrArg (fun z => jNumeratorPoly2 D ℂ *ᵥ z = _ ∧ hMulBound6 D ℂ *ᵥ z = _ ∧ BinaryPolynomial2 D ℂ *ᵥ z = _) ?_).mp this
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal = 1 + ad D.L ℂ (permutationTags v) + (2 : ℂ)⁻¹ • ad D.L ℂ (permutationTags v) ^ 2 := by
    change ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, mapMatrix_inv_two_smul, map_pow, ad_complexify]; rfl
  rw [periodPoint, e, show (fun i => -I * y i - D.w i / 2) = -I • permutationTags y - (2 : ℂ)⁻¹ • splitting_map ℂ D.w from
    funext fun i => by simp [permutationTags, splitting_map, div_eq_inv_mul]]
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, ad_mulVec_grading_vector b,
    ad_mulVec_grading_vector hs, ad_mul_vec_antisymm (permutationTags v) (permutationTags y), ad_mul_vec_antisymm s (permutationTags y), ad_mulVec_self, ad_grade_two_one_eq_zero hs b, ad_grade_two_one_eq_zero hs c, ad_grade_two_two_eq_zero hs d,
    ad_mulVec_of_grade_two (normalizedDeviationSum h) _ hs, complex_degree_eq_zero_of_base_point h, mulVec_zero]
  module
theorem mem_hermitian_domain_iff_exists_period (h : IsHodgeGenerator D y₀) (hWitness : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ hermitianDomain2 D (periodPoint D y₀ v₀ s₀) ↔ ∃ y ∈ tailComplementSum D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = periodPoint D y v s := by
  have p : ∀ {y v s}, IsHodgeGenerator D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → (fun i => -((jNumeratorPoly2 D ℂ *ᵥ periodPoint D y v s) i).im) = y := fun a b c => by
    rw [(liftPair_coordinate_components a b c).1]; funext i; simp [permutationTags, splitting_map]
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    refine ⟨y, (isPreconnected_connectedComponentIn.image (fun μ i => -((jNumeratorPoly2 D ℂ *ᵥ μ) i).im) (by fun_prop)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (F := periodPoints2 D) ⟨_, _, _, h, hWitness, hs, rfl⟩, p h hWitness hs⟩ ?_ ⟨_, q, p a b c⟩, v, b, s, c, rfl⟩
    rintro _ ⟨_, q, rfl⟩
    obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    exact (congrArg (IsHodgeGenerator D) (p a b c)).mpr a
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    refine ((isPreconnected_connectedComponentIn.prod ((G D ℝ 1).convex.isPreconnected.prod
      ((G D ℂ 2).restrictScalars ℝ).convex.isPreconnected)).image (fun t => periodPoint D t.1 t.2.1 t.2.2)
      (Continuous.continuousOn ?_)).subset_connectedComponentIn ⟨(y₀, v₀, s₀), ⟨mem_connectedComponentIn h, hWitness, hs⟩, rfl⟩ ?_
        ⟨(y, v, s), ⟨a, b, c⟩, rfl⟩
    · unfold periodPoint ad; fun_prop
    · rintro _ ⟨t, q, rfl⟩
      exact ⟨_, _, _, tailComplementSum.is_integral_saturated q.1, q.2.1, q.2.2, rfl⟩
theorem exists_siegel_point_of_compatible_complex {X : MatrixFamily g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ siegelProof g, hcLe2 τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have e3 : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : Siegel2.CoordinateFamily g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at e3; exact congrFun (congrFun e3 k) l
  rw [hcLe2, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp
theorem eq_of_commuting_siegel_images (l : coefficientNorm2) {τ τ' : Siegel2.CoordinateFamily g} (h : τ ∈ siegelProof g) (h' : τ' ∈ siegelProof g) (c : hcLe2 τ * hcLe2 τ' = hcLe2 τ' * hcLe2 τ) : τ = τ' := by
  obtain ⟨a, -, b, -⟩ := (l g).1 τ h
  obtain ⟨a', -, b', -⟩ := (l g).1 τ' h'
  refine (l g).2.1 h h' (sub_eq_zero.1 ((b.add b').isUnit.mul_right_eq_zero.1 ?_))
  simp only [Siegel2.extendModuli]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (c - a + a')
theorem complexify_injective2 {a b : Type} : Function.Injective (local_rules : Matrix a b ℝ → _) := map_injective ofReal_injective
theorem of_real_matrix_mul {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : local_rules (A * B) = local_rules A * local_rules B :=
  Matrix.map_mul (f := ofRealHom)
theorem graph_injOn_siegel_block (l : coefficientNorm2) (M : LieBlockAlgebraStatement) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) : InjOn MixedShimura2.inducedMap (siegelBlockMatrices g r) := fun T h T' h' e => by
  rw [(hwLe g r T h).2.2.1, (hwLe g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : tau2 T = tau2 T' := (l g).2.1 h.2 h'.2 (complexify_injective2 e.2.1)
  have b : lowerUnit T = lowerUnit T' := Matrix.ext fun i j => by simpa [local_rules] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, sub_left_inj] at c
  rw [← ((hCubeMul g r).1 T h).1, ← ((hCubeMul g r).1 T' h').1, a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) c]

namespace depth4
variable (k : depth4 D g r)
theorem exists_siegel_point_of_compatible (h : IsHodgeGenerator D y) (p : ∀ j, ArithmeticCompatibleForms D y (splitting_map ℝ (k.χ j))) : ∃ τ ∈ siegelProof g, hcLe2 τ = (2 : ℝ) • k.a ℝ y := by
  have e : ∀ j, ∀ u ∈ G D ℝ 1, k.a ℝ y *ᵥ hqMem3 ℝ (k.E j) *ᵥ u = hqMem3 ℝ (k.E j) *ᵥ ad D.L ℝ y *ᵥ u := fun j u q => by
    rw [k.a_mul_vec_e_mul_vec _ q, degree_eq_zero_of_base_point h, (proj_of_mem_grade_zero h.1).1, zero_smul, sub_zero]
  refine exists_siegel_point_of_compatible_complex (k.ext1 fun j u q => ?_) (PosDef.of_dotProduct_mulVec_pos ?_ fun u z => ?_)
  · have := congrArg (hqMem3 ℝ (k.E j) *ᵥ ·) (h.2.2.1.choose_spec u q).1
    simp only [← mulVec_mulVec, smul_mulVec, mulVec_smul, pow_two, e j _ q, e j _ (ad_mem_grade_add (j := 0) h.1 q), neg_mulVec, one_mulVec,
      mulVec_neg] at this ⊢
    linear_combination (norm := module) this
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    have := k.blockA_mem_symplectic (normalizedDeviationSum h) y
    simp only [IsInfinitesimallySymplectic, two_smul, transpose_neg, transpose_mul, transpose_add, J_transpose] at this ⊢
    linear_combination (norm := noncomm_ring) this + this
  · obtain ⟨j, c⟩ : ∃ j, hqMem3 ℝ (k.F j) *ᵥ u ≠ 0 := by_contra fun c => z (by
      rw [← k.sum_e_mul_vec_f_mul_vec u]; exact Finset.sum_eq_zero fun j _ => by rw [not_not.1 fun q => c ⟨j, q⟩, mulVec_zero])
    rw [star_trivial, ← k.sum_e_mul_vec_f_mul_vec u, sum_dotProduct]
    simp only [neg_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, e _ _ (k.f_mul_vec_mem_grade_one u), dotProduct_neg, dotProduct_smul,
      dotProduct_sum, k.E_symplectic_E_dotProduct, smul_ite, smul_zero, neg_ite, neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_neg, neg_neg, (projections_of_mem_grade_one (k.f_mul_vec_mem_grade_one u)).2.1,
      (projections_of_mem_grade_one (ad_mem_grade_add (j := 0) h.1 (k.f_mul_vec_mem_grade_one u))).2.1]
    refine Finset.sum_pos' (fun i _ => mul_nonneg two_pos.le ?_) ⟨j, Finset.mem_univ j, mul_pos two_pos (p j _ (k.f_mul_vec_mem_grade_one u) c)⟩
    by_cases c : hqMem3 ℝ (k.F i) *ᵥ u = 0
    exacts [by simp [c, -mulVec_mulVec], (p i _ (k.f_mul_vec_mem_grade_one u) c).le]
variable {R : Type} [Field R] [CharZero R] (S : SeparatedByPoints D k.χ) (M : LieBlockAlgebraStatement)
theorem rho_eq_block_components (x : Vec2 n R) : k.ρ R M x = toSubmodule2 (-slotDegree D R (jNumeratorPoly2 D R *ᵥ x)) (k.a R (jNumeratorPoly2 D R *ᵥ x)) (k.v R (hMulBound6 D R *ᵥ x)) (k.s R (BinaryPolynomial2 D R *ᵥ x)) := by
  rw [slotDegree_projZero, invariant_under_grade_zero_projection, v_proj_one, ad_period_on_grade_two]; rfl
theorem block_eq_rho_iff {c : R} {a v S x} : toSubmodule2 c a v S = k.ρ R M x ↔ (r = 0 ∨ c = -slotDegree D R x) ∧ a = k.a R x ∧ v = k.v R x ∧ S = k.s R x :=
  ((M g r).1 R _ _ 0 _ _ _ _ _ _).2.1
theorem rho_eq_rho_iff {x y : Vec2 n R} : k.ρ R M y = k.ρ R M x ↔ (r = 0 ∨ -slotDegree D R y = -slotDegree D R x) ∧ k.a R y = k.a R x ∧ k.v R y = k.v R x ∧
    k.s R y = k.s R x := k.block_eq_rho_iff M
theorem hRhoMulLe2 {x : Vec2 n R} (h : x ∈ G D R 2) : k.ρ R M x = toSubmodule2 0 0 0 (k.s R x) := by simp [k.rho_eq_block_components, projections_of_mem_grade_two h, slotDegree]
include S
theorem rank_zero_or_weight_degree_one : r = 0 ∨ slotDegree D R (splitting_map R D.w) = 1 :=
  S.imp And.left fun q => (ringHom_slotDegree (Rat.castHom R) _).symm.trans (by rw [q.2.1, map_one])
theorem annihilates_weight_vector : k.a R (splitting_map R D.w) = 0 := k.ext1 fun j u q => by
  rw [k.a_mul_vec_e_mul_vec _ q, (k.rank_zero_or_weight_degree_one S).resolve_left j.pos.ne', (proj_of_mem_grade_zero w0).1, ← W, mem_grade_iff2.1 q]; simp
theorem change_support_weight_bound (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) (h : IsHodgeGenerator D y) (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) {τ : Siegel2.CoordinateFamily g} (t : τ ∈ siegelProof g)
    (e : hcLe2 τ = (2 : ℝ) • k.a ℝ y) : ∃ T ∈ siegelBlockMatrices g r, tau2 T = τ ∧ lowerUnit T = k.v ℝ v ∧ MixedShimura2.inducedMap T = (2 * I) • k.ρ ℂ M (periodPoint D y v s) := by
  obtain ⟨a, b, c, d, -⟩ := (hCubeMul g r).2.1 τ t (k.v ℝ v) (k.s ℂ s) (isSymm_diagonal _)
  obtain ⟨hBase, f1, f2⟩ := liftPair_coordinate_components h hWitness hs
  have hyPos := of_real_mem_grade (k := 0) h.1
  have v1 := of_real_mem_grade hWitness
  have e1 : local_rules (hcLe2 τ) = (2 : ℂ) • k.a ℂ (permutationTags y) := by rw [e, two_smul, two_smul, ← map_add, ← map_add]; exact (k.map_blockA ofRealHom _).trans (congrArg _ (funext fun _ => ofReal_add _ _))
  have e2 : local_rules (k.v ℝ v) = k.v ℂ (permutationTags v) := k.map_blockV ofRealHom v
  have e3 : k.v ℂ (ad D.L ℂ (permutationTags y) *ᵥ permutationTags v) = k.a ℂ (permutationTags y) * k.v ℂ (permutationTags v) := by
    rw [k.blockV_ad_eq, ← k.v_proj_one (permutationTags y), (proj_of_mem_grade_zero hyPos).2.1, complex_degree_eq_zero_of_base_point h]; simp
  refine ⟨_, a, b, c, ?_⟩
  rw [(hwLe g r _ a).2.2.1, b, c, d, ← map_smul (k.ρ ℂ M), k.rho_eq_block_components, mulVec_smul, mulVec_smul, mulVec_smul, hBase, f1, f2,
    ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1, of_real_matrix_mul, show local_rules (scaledBoxBudget _ _) = scaledBoxBudget (local_rules _) (local_rules _) from map_symplectic_bracket ofRealHom _ _, of_real_matrix_mul, e1, e2]
  simp only [map_smul, map_sub, map_add, k.annihilates_weight_vector S, e3, k.s_ad_mul_vec (normalizedDeviationSum h) (permutationTags v), slotDegree_ad_eq_zero, slotDegree_of_positive_grade v1, scaledBoxBudget, Matrix.smul_mul, Matrix.mul_smul,
    transpose_smul]
  refine ⟨(k.rank_zero_or_weight_degree_one (R := ℂ) S).imp_right fun q => ?_, ?_, ?_, ?_⟩
  · rw [slotDegree, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← slotDegree, ← slotDegree, q, complex_degree_eq_zero_of_base_point h]; simp only [smul_eq_mul]; ring
  all_goals match_scalars <;> ring_nf <;> simp
variable {L' : LieLattice2 m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : IntegralAdjoints D L' α β) (h : IsHodgeGenerator D y₀)
include A h
theorem inj (x : Vec2 n ℚ) (e : k.ρ ℚ M x = 0) (q : α *ᵥ x = 0) : x = 0 := by
  suffices t : x ∈ G D ℚ 0 ∧ ad D.L ℚ x = 0 by
    have z : ad D.L ℝ (splitting_map ℝ x) = 0 := (ad_map_ringHom (Rat.castHom ℝ) x).symm.trans (by rw [t.2, Matrix.map_zero _ (map_zero _)])
    exact funext fun i => Rat.cast_eq_zero.1 (congrFun (A.matrixCentralizer (d := splitting_map ℝ x) h (map_mem_grade (Rat.castHom ℝ) t.1)
      (A.hKerIff.2 (by rw [z, mul_zero])) (by simp [killing_eq_trace_ad_mul, z]) (by simp [killing_eq_trace_ad_mul, z])) i)
  obtain ⟨-, w⟩ | ⟨hrZeroCond, -, N, p⟩ := S
  · exact ⟨leadingSubstitution w x, matrix_ext_of_mul_vec fun u => ((A.mul_vec_eq_zero_iff_central_grade_zero (leadingSubstitution w x)).1 q u (leadingSubstitution w u)).trans (zero_mulVec u).symm⟩
  obtain ⟨c, e0, e1, e2⟩ := (k.rho_eq_rho_iff M).1 (e.trans (map_zero (k.ρ ℚ M)).symm)
  rw [map_zero] at e0 e1 e2
  have c : slotDegree D ℚ x = 0 := by simpa [slotDegree] using c.resolve_left hrZeroCond
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hrZeroCond)
  have u : ∀ z, hqMem3 ℚ (k.E j) *ᵥ z = 0 → hMulBound6 D ℚ *ᵥ z = 0 := fun z a => by
    simpa [a, -mulVec_mulVec] using (k.F_E_mulVec (i := j) (j := j) z).symm
  have hMulVecZero : BinaryPolynomial2 D ℚ *ᵥ x = 0 := funext fun i => by
    obtain ⟨j, j', p⟩ := p i
    have := fun j => (diagonal_apply_eq _ j).symm.trans (congrFun (congrFun e2 j) j)
    rw [p (BinaryPolynomial2 D ℚ *ᵥ x), ← ratCastVec_rat (k.χ j), ← ratCastVec_rat (k.χ j'), this, this]; simp
  have x0 : x ∈ G D ℚ 0 := by
    rw [← exists_scaled_trace_projection (D := D) x, hMulVecZero, u x (funext fun i => congrFun (congrFun e1 i) j), add_zero, add_zero]; exact proj_zero_mul_vec_mem_grade_zero x
  refine ⟨x0, matrix_ext_of_mul_vec fun z => ?_⟩
  have := k.a_mul_vec_e_mul_vec (j := j) x (proj_one_mul_vec_mem_grade_one z)
  rw [e0, c, (proj_of_mem_grade_zero x0).1, zero_smul, sub_zero, zero_mulVec] at this
  rw [← exists_scaled_trace_projection (D := D) z, mulVec_add, mulVec_add, (A.mul_vec_eq_zero_iff_central_grade_zero x0).1 q _ (proj_zero_mul_vec_mem_grade_zero z), ad_mulVec_of_grade_two (normalizedDeviationSum h) _ (rho_inv_mul_rho z), c, ← (projections_of_mem_grade_one (ad_mem_grade_add x0 (proj_one_mul_vec_mem_grade_one z))).2.1,
    u _ this.symm]
  simp
theorem eq_of_rho_and_projection_eq {x x' : Vec2 n R} (e : k.ρ R M x = k.ρ R M x') (q : hqMem3 R α *ᵥ x = hqMem3 R α *ᵥ x') : x = x' :=
  sub_eq_zero.1 (eq_zero_of_dual_comp fun φ => k.inj S M A h _ (by
    rw [← sub_eq_zero, ← map_sub, ← k.sum_single_rho] at e
    rw [← k.sum_single_rho, ← Matrix.map_zero φ φ.map_zero, ← e]
    exact (Finset.sum_congr rfl fun i _ => (map_dual_smul_ratCast φ _ _).symm).trans (map_sum φ.mapMatrix _ _).symm)
    (by rw [← dual_comp_ratCast_mulVec, mulVec_sub, q, sub_self]; exact funext fun _ => φ.map_zero))
theorem rel (l : coefficientNorm2) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) (p : ∀ j, ArithmeticCompatibleForms D y₀ (splitting_map ℝ (k.χ j))) (hWitness : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ hermitianDomain2 D (periodPoint D y₀ v₀ s₀) ↔ ∃ x ∈ siegelBlockMatrices g r ×ˢ PureShimura2.hermitianDomain2 L' (hqMem3 ℝ α *ᵥ y₀), permutationTags x.2 = I • hqMem3 ℂ α *ᵥ μ ∧
      MixedShimura2.inducedMap x.1 = (2 * I) • k.ρ ℂ M μ := by
  have c : ∀ y, permutationTags (hqMem3 ℝ α *ᵥ y) = hqMem3 ℂ α *ᵥ permutationTags y := fun y => by rw [complexify_mulVec2, ← map_rat_matrix ofRealHom]; rfl
  have f : ∀ {y v s}, IsHodgeGenerator D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → permutationTags (hqMem3 ℝ α *ᵥ y) = I • hqMem3 ℂ α *ᵥ periodPoint D y v s := fun a b d => by
    rw [← A.alpha_mul_projZero (R := ℂ), ← mulVec_mulVec, (liftPair_coordinate_components a b d).1, mulVec_sub, mulVec_smul, mulVec_smul, A.annihilates_weight_vector, c]; simp [smul_smul]
  rw [mem_hermitian_domain_iff_exists_period h hWitness hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, a, v, b, s, d, rfl⟩
    obtain ⟨τ, t, e⟩ := k.exists_siegel_point_of_compatible (tailComplementSum.is_integral_saturated a) fun j => (A.share_channel_of_mem_component h a).1 _ (p j)
    obtain ⟨T, q, -, -, u⟩ := k.change_support_weight_bound S M hCubeMul hwLe (tailComplementSum.is_integral_saturated a) b d t e
    exact ⟨(T, _), ⟨q, A.maps_to_hermitian_domain h a⟩, f (tailComplementSum.is_integral_saturated a) b d, u⟩
  rintro ⟨⟨T, z⟩, ⟨q, o⟩, e1, e2⟩
  obtain ⟨y, a, rfl, u⟩ := A.jet_block_map_eq_top h o
  have hy := tailComplementSum.is_integral_saturated a
  have hyPos := of_real_mem_grade (k := 0) hy.1
  obtain ⟨τ, t, e⟩ := k.exists_siegel_point_of_compatible hy fun j => u.1 _ (p j)
  obtain ⟨v, b, b'⟩ : ∃ v ∈ G D ℝ 1, k.v ℝ v = k.v ℝ fun i => (((2 * I) • μ) i).im := ⟨_, proj_one_mul_vec_mem_grade_one _, k.v_proj_one _⟩
  obtain ⟨s, d, d'⟩ : ∃ s ∈ G D ℂ 2, (I / 2) • ad D.L ℂ (permutationTags v) *ᵥ ad D.L ℂ (permutationTags y) *ᵥ permutationTags v + s = BinaryPolynomial2 D ℂ *ᵥ μ :=
    ⟨_, sub_mem (rho_inv_mul_rho μ) (Submodule.smul_mem _ _ (ad_mem_grade_add (j := 1) (k := 1) (of_real_mem_grade b) (ad_mem_grade_add (j := 0) (k := 1) hyPos (of_real_mem_grade b)))), add_sub_cancel _ _⟩
  obtain ⟨T', q', t1, t2, e3⟩ := k.change_support_weight_bound S M hCubeMul hwLe hy b d t e
  refine ⟨y, a, _, b, _, d, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    (k.eq_of_rho_and_projection_eq (x := (2 * I) • μ) (x' := (2 * I) • periodPoint D y v s) S M A h ?_ ?_)⟩
  swap
  · rw [mulVec_smul, mulVec_smul, mul_smul, mul_smul, ← e1, ← f hy b d]
  rw [← map_smul] at e2 e3
  obtain ⟨a0, a1, a2, -⟩ := (k.block_eq_rho_iff M).1 ((hwLe g r T q).2.2.1.symm.trans e2)
  obtain ⟨hKPart, hSecond, hThird, -⟩ := (k.block_eq_rho_iff M).1 ((hwLe g r T' q').2.2.1.symm.trans e3)
  have g1 : tau2 T = τ := eq_of_commuting_siegel_images l q.2 t (complexify_injective2 (by
    have := k.blockA_ad_eq_commutator (jNumeratorPoly2 D ℂ *ᵥ (2 * I) • μ - (2 : ℂ) • permutationTags y) (permutationTags y)
    rw [(A.mul_vec_eq_zero_iff_central_grade_zero (sub_mem (proj_zero_mul_vec_mem_grade_zero _) (Submodule.smul_mem _ _ hyPos))).1 (by
      rw [mulVec_sub, mulVec_mulVec, A.alpha_mul_projZero, mulVec_smul, mulVec_smul, mul_smul, ← e1, c, sub_self]) _ hyPos, map_zero, map_sub, k.invariant_under_grade_zero_projection,
      two_smul ℂ (permutationTags y), map_add, ← show local_rules (k.a ℝ y) = k.a ℂ (permutationTags y) from k.map_blockA ofRealHom y] at this
    rw [of_real_matrix_mul, of_real_matrix_mul, a1, e, two_smul ℝ, show local_rules (k.a ℝ y + k.a ℝ y) = local_rules _ + local_rules _ from Matrix.map_add _ ofReal_add _ _]
    linear_combination (norm := noncomm_ring) -this - this))
  have g2 : lowerUnit T = lowerUnit T' := by
    rw [t2, b']
    ext i j
    have := congrArg im (congrFun (congrFun a2 i) j)
    generalize (2 * I) • μ = ν at this ⊢
    simpa [local_rules, depth4.v, hqMem3, mulVec, dotProduct] using this
  refine (k.rho_eq_rho_iff M).2 ⟨a0.elim .inl fun a0 => hKPart.imp_right a0.symm.trans, by rw [← a1, ← hSecond, g1, t1],
    by rw [← a2, ← hThird, g1, g2, t1], ?_⟩
  rw [map_smul, map_smul, ← k.ad_period_on_grade_two, ← k.ad_period_on_grade_two (periodPoint _ _ _ _), (liftPair_coordinate_components hy b d).2.2, d']
end depth4

theorem coordinate_embedding_exists_of_inputs (l : coefficientNorm2) (M : LieBlockAlgebraStatement) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) (sp : LinearGroup.SiegelModelExists) (pd : LinearGroup.ProductDatumExists) : coordinateEmbeddingExists := by
  rintro n D _ ⟨y₀, v₀, s₀, h, hWitness, hs, rfl⟩
  obtain ⟨m, L', α, β, A⟩ := exists_integral_adjoints D
  obtain ⟨r, _, p, S⟩ := ratIndicator h
  obtain ⟨g, k, rfl⟩ := exists_symbol_of_positive h _ p
  obtain ⟨spData, ρ, π, sg⟩ := sp g
  obtain ⟨E, e, pr⟩ := pd spData ⟨m, L', _, A.periodPoints2 h⟩
  have c : ∀ x i j, k.ρ ℚ M x (MixedShimura2.e3 g r (.inl i)) (MixedShimura2.e3 g r (.inr (.inr j))) = (hqMem3 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [depth4.ρ, depth4.ρ₀, toSubmodule2, MixedShimura2.matrixBlock, depth4.v]
  have c' : ∀ (v : Fin r → Vec2 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (MixedShimura2.e3 g r (.inl i)) (MixedShimura2.e3 g r (.inr (.inr j)))) =
      ∑ j, hqMem3 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨g, r, ⟨_, spData, E, ρ, π, e, sg, pr⟩, D.u.map (k.s ℚ), ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ siegelBlockMatrices g r ×ˢ PureShimura2.hermitianDomain2 L' (hqMem3 ℝ α *ᵥ y₀) ∧ permutationTags x.2 = I • hqMem3 ℂ α *ᵥ μ ∧ MixedShimura2.inducedMap x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.rho_ad_eq_commutator M (normalizedDeviationSum h) x⟩, ⟨A.rank_eq2, k.inj S M A h, ?_, fun x q => (A.mul_vec_eq_zero_iff_central_grade_zero (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.f_mul_vec_mem_grade_one u, (c' _).trans (k.sum_e_mul_vec_f_mul_vec u)⟩⟩, fun s q d i => ?_⟩⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.hRhoMulLe2 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.hRhoMulLe2 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.blockA_mem_symplectic (normalizedDeviationSum h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (MixedShimura2.lowerRightBlock2 g r), ← ratCastVec_rat D.w, k.rho_eq_block_components, MixedShimura2.lowerRightBlock2,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.block_eq_rho_iff M).2 ⟨(k.rank_zero_or_weight_degree_one (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [slotDegree_projZero, q]; simp [slotDegree]
    · simp [proj_of_mem_grade_zero w0, k.annihilates_weight_vector S]
  · have := k.rel (μ := μ) S M A h l hCubeMul hwLe p hWitness hs
    rw [show ∑ i, μ i • MixedShimura2.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.sum_single_rho M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (graph_injOn_siegel_block l M hCubeMul hwLe q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.F_E_mulVec, projections_of_mem_grade_one (a j), projections_of_mem_grade_one (b j), -mulVec_mulVec] using
      congrArg (hqMem3 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (projections_of_mem_grade_two q).2.2, (proj_of_mem_grade_zero (leadingSubstitution w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.hRhoMulLe2 M q, toSubmodule2, MixedShimura2.matrixBlock, depth4.s, projections_of_mem_grade_two q, ratCastVec_rat] using d (MixedShimura2.e3 g r (.inr (.inl j))) (MixedShimura2.e3 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem coordinate_embedding_exists (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) : coordinateEmbeddingExists := coordinate_embedding_exists_of_inputs a.G.f.hCoefficientNorm a.l.hML2 a.l.hSymmetricInput a.l.hMFourth y.exists_representation_and_projection y.pd
end MixedShimura3.S
