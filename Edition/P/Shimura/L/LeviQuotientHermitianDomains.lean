/- Reading edition
Studies rational maps from the degree-zero part onto a quotient Lie lattice, showing they
respect brackets and Killing traces and map connected components of the Hermitian domain
bijectively onto the quotient domain.
-/

import P.Shimura.L.LieQuotientsAndSymplecticBases

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.S
open Matrix PureShimura2 PureShimura2.L Set
open NormedSpace (exp)
variable {n m : ℕ} {D : ActionCompatibilityData n} {L' : LieLattice2 m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ}
  {R : Type} [Field R] [CharZero R]

structure IntegralAdjoints (D : ActionCompatibilityData n) (L' : LieLattice2 m) (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin m) ℚ) : Prop where
  inv : α * β = 1
  exists_injective_family_of_distinct_fibers : jNumeratorPoly2 D ℚ * β = β
  ker : ∀ x, α *ᵥ x = 0 ↔ jNumeratorPoly2 D ℚ * ad D.L ℚ x = 0
  hom : ∀ x, α * ad D.L ℚ x = ad L' ℚ (α *ᵥ x) * α
theorem invariant_under_grade_zero_projection {M : Matrix (Fin m) (Fin n) R} (h : ∀ x, jNumeratorPoly2 D R * ad D.L R x = 0 → M *ᵥ x = 0) : M * jNumeratorPoly2 D R = M := matrix_ext_of_mul_vec fun v => by
  rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact h _ (by rw [projZero_mul_ad, mulVec_sub, (proj_of_mem_grade_zero (proj_zero_mul_vec_mem_grade_zero v)).1, sub_self, ad_zero, zero_mul])
theorem exists_integral_adjoints (D : ActionCompatibilityData n) : ∃ (m : ℕ) (L' : LieLattice2 m), ∃ α β, IntegralAdjoints D L' α β := by
  obtain ⟨m, L', α, β, a, b, c⟩ := exists_lie_lattice_quotient_of_ad_stable (L := D.L) (LinearMap.ker (LinearMap.mulLeft ℚ (jNumeratorPoly2 D ℚ) ∘ₗ adLinear D.L ℚ)) fun x y h => by
    change jNumeratorPoly2 D ℚ * ad D.L ℚ _ = 0 at *
    rw [ad_bracket_eq_commutator, mul_sub, ← mul_assoc, ← mul_assoc, h, ← projZero_ad_projZero, mul_assoc _ _ (ad _ _ y), h]; simp
  exact ⟨m, L', α, jNumeratorPoly2 D ℚ * β, by rw [← Matrix.mul_assoc, invariant_under_grade_zero_projection fun x => (b x).2, a], by rw [← Matrix.mul_assoc, projZero_idempotent], b, c⟩
namespace IntegralAdjoints
variable (A : IntegralAdjoints D L' α β) {x y : Vec2 n R}
include A
theorem alpha_beta_mulVec (u : Vec2 m R) : hqMem3 R α *ᵥ hqMem3 R β *ᵥ u = u := by rw [mulVec_mulVec, ← ratCastMatrix_mul2, A.inv, ratCastMatrix_one, one_mulVec]
theorem beta_mulVec_mem_grade_zero (u : Vec2 m R) : hqMem3 R β *ᵥ u ∈ G D R 0 := by rw [← A.exists_injective_family_of_distinct_fibers, ratCastMatrix_mul2, ratCast_projZero, ← mulVec_mulVec]; exact proj_zero_mul_vec_mem_grade_zero _
theorem hKerIff : hqMem3 R α *ᵥ x = 0 ↔ jNumeratorPoly2 D R * ad D.L R x = 0 :=
  ⟨fun h => matrix_ext_of_map_dual_eq fun φ => by
    rw [← ratCast_projZero, map_rat_matrix_mul, functional_comp_ad_mulVec, (A.ker _).1 (by rw [← dual_comp_ratCast_mulVec, h]; exact funext fun _ => φ.map_zero), Matrix.map_zero _ φ.map_zero],
  fun h => eq_zero_of_dual_comp fun φ => by rw [dual_comp_ratCast_mulVec, A.ker, ← functional_comp_ad_mulVec, ← map_rat_matrix_mul, ratCast_projZero, h, Matrix.map_zero _ φ.map_zero]⟩
theorem cast_mul_ad (x : Vec2 n R) : hqMem3 R α * ad D.L R x = ad L' R (hqMem3 R α *ᵥ x) * hqMem3 R α :=
  matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, functional_comp_ad_mulVec, functional_comp_ad_mulVec, dual_comp_ratCast_mulVec, A.hom]
theorem alpha_ad_mulVec2 (x y : Vec2 n R) : hqMem3 R α *ᵥ ad D.L R x *ᵥ y = ad L' R (hqMem3 R α *ᵥ x) *ᵥ hqMem3 R α *ᵥ y := by
  rw [mulVec_mulVec, A.cast_mul_ad, ← mulVec_mulVec]
theorem alpha_mul_projZero : hqMem3 R α * jNumeratorPoly2 D R = hqMem3 R α := invariant_under_grade_zero_projection fun _ => A.hKerIff.2
theorem annihilates_weight_vector : hqMem3 R α *ᵥ splitting_map R D.w = 0 := A.hKerIff.2 (matrix_ext_of_mul_vec fun v => by
  rw [projZero_mul_ad, (proj_of_mem_grade_zero w0).1, ← mulVec_mulVec, ← W, mem_grade_iff2.1 (proj_zero_mul_vec_mem_grade_zero v)]; simp)
theorem mul_vec_eq_zero_iff_central_grade_zero (hx : x ∈ G D R 0) : hqMem3 R α *ᵥ x = 0 ↔ ∀ y ∈ G D R 0, ad D.L R x *ᵥ y = 0 := by
  rw [A.hKerIff, projZero_mul_ad, (proj_of_mem_grade_zero hx).1]
  exact ⟨fun h y m => by rw [← (proj_of_mem_grade_zero m).1, mulVec_mulVec, h, zero_mulVec], fun h => matrix_ext_of_mul_vec fun v => by
    rw [← mulVec_mulVec, h _ (proj_zero_mul_vec_mem_grade_zero v), zero_mulVec]⟩
theorem killing_alpha_eq_trace (x y : Vec2 n R) :
    (hqMem3 R α *ᵥ x) ⬝ᵥ killingMatrix2 L' R *ᵥ hqMem3 R α *ᵥ y = (jNumeratorPoly2 D R * ad D.L R x * (jNumeratorPoly2 D R * ad D.L R y)).trace := by
  have q : jNumeratorPoly2 D R * ad D.L R y * hqMem3 R β * hqMem3 R α = jNumeratorPoly2 D R * ad D.L R y := matrix_ext_of_mul_vec fun v => by
    have := congrArg (· *ᵥ y) (A.hKerIff.1 (show hqMem3 R α *ᵥ (v - hqMem3 R β *ᵥ hqMem3 R α *ᵥ v) = 0 by rw [mulVec_sub, A.alpha_beta_mulVec, sub_self]))
    simp only [← mulVec_mulVec, zero_mulVec] at this ⊢
    rw [ad_mul_vec_antisymm, mulVec_neg, neg_eq_zero, mulVec_sub, mulVec_sub, sub_eq_zero] at this
    exact this.symm
  rw [killing_eq_trace_ad_mul, ← q, ← Matrix.mul_assoc, trace_mul_comm _ (hqMem3 R α)]
  refine congrArg _ (matrix_ext_of_mul_vec fun u => ?_)
  simp only [← Matrix.mul_assoc, A.alpha_mul_projZero]
  simp only [← mulVec_mulVec, A.alpha_ad_mulVec2]
  rw [mulVec_mulVec _ (hqMem3 R α), A.alpha_mul_projZero, A.alpha_ad_mulVec2, A.alpha_beta_mulVec]
end IntegralAdjoints

theorem involution_intertwines_ad_of_cubic {L : LieLattice2 n} {δ : SquareMatrix n R} (d : ∀ y z, δ *ᵥ ad L R y *ᵥ z = ad L R (δ *ᵥ y) *ᵥ z + ad L R y *ᵥ δ *ᵥ z) {x u : Vec2 n R}
    (hx : (δ ^ 3) *ᵥ x = -(δ *ᵥ x)) (hu : (δ ^ 3) *ᵥ u = -(δ *ᵥ u))
    (h : (δ ^ 3) *ᵥ ad L R x *ᵥ δ *ᵥ u = -(δ *ᵥ ad L R x *ᵥ δ *ᵥ u)) :
    (1 + (2 : R) • δ ^ 2) *ᵥ ad L R ((1 + (2 : R) • δ ^ 2) *ᵥ x) *ᵥ u = ad L R x *ᵥ (1 + (2 : R) • δ ^ 2) *ᵥ u := by
  simp only [pow_three, ← mulVec_mulVec] at hx hu
  simp only [pow_three, pow_two, ← mulVec_mulVec, d, mulVec_add, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul, ad_add, ad_smul,
    hx, hu, mulVec_neg, ad_neg, neg_mulVec] at h ⊢
  linear_combination (norm := module) (4 / 3 : R) • h
theorem transpose_killing_mul_eq_self {L : LieLattice2 n} (y : Vec2 n R) : (killingMatrix2 L R * twistMatrix L y)ᵀ = killingMatrix2 L R * twistMatrix L y := by
  have := ad_transpose_killing (L := L) y
  simp only [twistMatrix, transpose_mul, transpose_add, transpose_one, two_smul, pow_two, killing_matrix_transpose]
  linear_combination (norm := noncomm_ring) 2 * ((ad L R y)ᵀ * this - this * ad L R y)
variable {J J' J₀ d : Vec2 n ℝ}
theorem trace_neg_of_hermitian (h : IsHodgeGenerator D J) {x : Vec2 n ℝ} (hx : x ∈ G D ℝ 0) (z : jNumeratorPoly2 D ℝ * ad D.L ℝ x ≠ 0) :
    (jNumeratorPoly2 D ℝ * ad D.L ℝ x * (jNumeratorPoly2 D ℝ * ad D.L ℝ (twistMatrix D.L J *ᵥ x))).trace < 0 := by
  obtain ⟨H, e⟩ : ∃ H : SquareMatrix n ℝ, ∀ v, H *ᵥ v = jNumeratorPoly2 D ℝ *ᵥ v - slotDegree D ℝ (jNumeratorPoly2 D ℝ *ᵥ v) • splitting_map ℝ D.w :=
    ⟨(1 - vecMulVec (splitting_map ℝ D.w) _) * jNumeratorPoly2 D ℝ, fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, slotDegree, dotProduct_comm]⟩
  have h0 : ∀ v, H *ᵥ v ∈ G D ℝ 0 := fun v => e v ▸ sub_mem (proj_zero_mul_vec_mem_grade_zero v) ((G D ℝ 0).smul_mem _ w0)
  have h1 : ∀ y ∈ G D ℝ 0, jNumeratorPoly2 D ℝ * ad D.L ℝ y = ad D.L ℝ y * H ∧ H * (ad D.L ℝ y * H) = ad D.L ℝ y * H := fun y m =>
    ⟨matrix_ext_of_mul_vec fun v => by rw [projZero_mul_ad, (proj_of_mem_grade_zero m).1, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_sub, mulVec_smul, ad_mulVec_grading_vector m]; simp,
      matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, e, (proj_of_mem_grade_zero (ad_mem_grade_add m (h0 v))).1, slotDegree_ad_eq_zero, zero_smul, sub_zero]⟩
  have mt : twistMatrix D.L J *ᵥ x ∈ G D ℝ 0 := by
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem hx ((G D ℝ 0).smul_mem _ (ad_mem_grade_add (j := 0) h.1 (ad_mem_grade_add (j := 0) h.1 hx)))
  have h2 : twistMatrix D.L J * (ad D.L ℝ (twistMatrix D.L J *ᵥ x) * H) = ad D.L ℝ x * twistMatrix D.L J * H := matrix_ext_of_mul_vec fun v => by
    simp only [← mulVec_mulVec]
    exact involution_intertwines_ad_of_cubic (base_scale_input J) (h.2.1 _ hx).1 (h.2.1 _ (h0 v)).1 (h.2.1 _ (ad_mem_grade_add hx (ad_mem_grade_add (j := 0) h.1 (h0 v)))).1
  refine LT.A.trace_mul_neg (Q := -(Hᵀ * (killingMatrix2 D.L ℝ * twistMatrix D.L J) * H) + (1 - H)ᵀ * (1 - H)) (PosDef.of_dotProduct_mulVec_pos ?_ fun v v0 => ?_) ?_ z
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_add, transpose_neg, transpose_mul, transpose_mul Hᵀ, transpose_killing_mul_eq_self, transpose_mul]; simp [mul_assoc]
  · rw [star_trivial, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec _ (1 - H)ᵀ,
      dotProduct_mulVec v, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose]
    by_cases c : H *ᵥ v = 0
    · rw [sub_mulVec, c]
      simpa using (dotProduct_self_star_pos_iff (v := v)).2 v0
    · have := (h.2.1 _ (h0 v)).2 c (e v ▸ traceOrthogonal (normalizedDeviationSum h) _)
      exact add_pos_of_pos_of_nonneg (neg_pos.2 this) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · have a := congrArg transpose (h1 x hx).2
    have b := (h1 _ mt).2
    have c := ad_transpose_killing (L := D.L) x
    rw [(h1 x hx).1, (h1 _ mt).1]
    simp only [transpose_mul, transpose_sub, transpose_one] at a ⊢
    linear_combination (norm := noncomm_ring) -(a * (killingMatrix2 D.L ℝ * twistMatrix D.L J * H + 1 - H)) - Hᵀ * c * twistMatrix D.L J * H -
      Hᵀ * killingMatrix2 D.L ℝ * h2 - (Hᵀ * killingMatrix2 D.L ℝ * twistMatrix D.L J + 1 - Hᵀ) * b
theorem IntegralAdjoints.periodPoints2 (A : IntegralAdjoints D L' α β) (h : IsHodgeGenerator D J) : hqMem3 ℝ α *ᵥ J ∈ PureShimura2.periodPoints2 L' := by
  refine ⟨matrix_ext_of_mul_vec fun u => ?_, PosDef.of_dotProduct_mulVec_pos (congrArg (-·) (transpose_killing_mul_eq_self _)) fun u u0 => ?_⟩
  · simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_neg, A.alpha_ad_mulVec2, A.alpha_beta_mulVec] using congrArg (hqMem3 ℝ α *ᵥ ·) (h.2.1 _ (A.beta_mulVec_mem_grade_zero u)).1
  · have := trace_neg_of_hermitian h (A.beta_mulVec_mem_grade_zero u) fun z => u0 ((A.alpha_beta_mulVec u).symm.trans (A.hKerIff.2 z))
    rw [← A.killing_alpha_eq_trace] at this
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, twistMatrix, pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      mulVec_add (hqMem3 ℝ α), mulVec_smul (hqMem3 ℝ α), A.alpha_ad_mulVec2, A.alpha_beta_mulVec] using this

def ArithmeticCompatibleForms (D : ActionCompatibilityData n) (J χ : Vec2 n ℝ) : Prop := ∀ v ∈ G D ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v
theorem sigma_equivariant {a a' : SquareMatrix n ℝ} (ha : harm D.L a) (e : a * a' = 1) (w : a *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s)
    (h : IsHodgeGenerator D J) : IsHodgeGenerator D (a *ᵥ J) ∧ ∀ χ, ArithmeticCompatibleForms D J χ → ArithmeticCompatibleForms D (a *ᵥ J) χ := by
  have g : ∀ {b : SquareMatrix n ℝ}, harm D.L b → b *ᵥ splitting_map ℝ D.w = splitting_map ℝ D.w → ∀ k, ∀ x ∈ G D ℝ k, b *ᵥ x ∈ G D ℝ k := fun hb w k x m => by
    rw [mem_grade_iff2, ← mulVec_smul, ← mem_grade_iff2.1 m, W, hb.monoElt, w]
  have s : ∀ k, ∀ x ∈ G D ℝ k, ∃ y ∈ G D ℝ k, (x ≠ 0 → y ≠ 0) ∧ x = a *ᵥ y := fun k x m => by
    have : x = a *ᵥ a' *ᵥ x := by rw [mulVec_mulVec, e, one_mulVec]
    refine ⟨_, g (ha.inv2 e) ?_ k x m, fun x0 z => x0 (by rw [this, z, mulVec_zero]), this⟩
    conv_lhs => rw [← w, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
  have k : ∀ u v, (a *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ a *ᵥ v = u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ha.killingMatrix2 e]
  have p : ∀ χ, ArithmeticCompatibleForms D J χ → ArithmeticCompatibleForms D (a *ᵥ J) χ := fun χ p v m v0 => by
    obtain ⟨y, my, hyPos, rfl⟩ := s _ v m
    rw [← ha.monoElt, ← ha.monoElt, f _ (ad_mem_grade_add my (ad_mem_grade_add (j := 0) h.1 my))]
    exact p y my (hyPos v0)
  obtain ⟨h0, h1, ⟨χ, h2⟩, h3⟩ := h
  refine ⟨⟨g ha w 0 J h0, fun x m => ?_, ⟨χ, fun v m => ⟨?_, p χ (fun v m => (h2 v m).2) v m⟩⟩, fun s m => ?_⟩, p⟩
  · obtain ⟨y, my, hyPos, rfl⟩ := s _ x m
    refine ⟨?_, fun x0 q => ?_⟩
    · simpa only [pow_three, ← mulVec_mulVec, mulVec_neg, ha.monoElt] using congrArg (a *ᵥ ·) (h1 y my).1
    · have := (h1 y my).2 (hyPos x0) (by rw [← k, w, q])
      rw [← mulVec_mulVec, ← k] at this
      simpa only [pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_add a, mulVec_smul a, ha.monoElt] using this
  · obtain ⟨y, my, -, rfl⟩ := s _ v m
    simpa only [pow_two, ← mulVec_mulVec, smul_mulVec, mulVec_smul a, mulVec_neg, ha.monoElt] using congrArg (a *ᵥ ·) (h2 y my).1
  · rw [← f s m, ← ha.monoElt, h3 s m, mulVec_zero]
theorem exp_mulVec_of_mulVec_eq_zero {N : SquareMatrix n ℝ} {v : Vec2 n ℝ} (h : N *ᵥ v = 0) : exp N *ᵥ v = v := funext fun i => by
  have := LT.A.mul_exp_of_intertwine (φ := of fun i (_ : Fin 1) => v i) (M := 0) (N := N)
    ((Matrix.mul_zero _).trans (Matrix.ext fun i _ => (congrFun h i).symm))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact (congrFun (congrFun this i) 0).symm
abbrev tailComplementSum (D : ActionCompatibilityData n) (J₀ : Vec2 n ℝ) := connectedComponentIn {J | IsHodgeGenerator D J} J₀
def shareChannel (D : ActionCompatibilityData n) (α : Matrix (Fin m) (Fin n) ℚ) (J₀ J : Vec2 n ℝ) : Prop := (∀ χ, ArithmeticCompatibleForms D J₀ χ → ArithmeticCompatibleForms D J χ) ∧
  ∀ z ∈ G D ℝ 0, hqMem3 ℝ α *ᵥ z = 0 → z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (J - J₀) = 0
theorem tailComplementSum.is_integral_saturated (h : J ∈ tailComplementSum D J₀) : IsHodgeGenerator D J := connectedComponentIn_subset {J | IsHodgeGenerator D J} J₀ h
namespace IntegralAdjoints
variable (A : IntegralAdjoints D L' α β)
include A
theorem maps_to_hermitian_domain (h : IsHodgeGenerator D J₀) : MapsTo (hqMem3 ℝ α).mulVec (tailComplementSum D J₀) (PureShimura2.hermitianDomain2 L' (hqMem3 ℝ α *ᵥ J₀)) := fun _ m =>
  (isPreconnected_connectedComponentIn.image (hqMem3 ℝ α).mulVec
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := PureShimura2.periodPoints2 L')
    (mem_image_of_mem _ (mem_connectedComponentIn h)) (image_subset_iff.2 fun _ q => A.periodPoints2 (tailComplementSum.is_integral_saturated q)) (mem_image_of_mem _ m)
theorem jet_block_map_eq_top (h : IsHodgeGenerator D J₀) {y : Vec2 m ℝ} (hy : y ∈ PureShimura2.hermitianDomain2 L' (hqMem3 ℝ α *ᵥ J₀)) : ∃ J ∈ tailComplementSum D J₀, hqMem3 ℝ α *ᵥ J = y ∧ shareChannel D α J₀ J := by
  obtain ⟨Z, -, -, rfl⟩ := (cayley_param_bijection m L' _ (A.periodPoints2 h)).2.2.2.2.2.1 y hy
  obtain ⟨Y, hYMemGradeZero, hYSlotDegreeZero, rfl⟩ : ∃ Y ∈ G D ℝ 0, slotDegree D ℝ Y = 0 ∧ hqMem3 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.beta_mulVec_mem_grade_zero Z) ((G D ℝ 0).smul_mem _ w0),
    by rw [weight_eq_killing_quotient, traceOrthogonal (normalizedDeviationSum h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.annihilates_weight_vector, A.alpha_beta_mulVec, smul_zero, sub_zero]⟩
  have p := fun t : ℝ => sigma_equivariant (a := exp (t • ad D.L ℝ Y)) (ad_smul (L := D.L) t Y ▸ exp_ad_intertwines_ad _) (exp_mul_exp_neg _)
    (exp_mulVec_of_mulVec_eq_zero (by rw [smul_mulVec, ad_mulVec_grading_vector hYMemGradeZero]; simp)) (fun s m => exp_mulVec_of_mulVec_eq_zero (by rw [smul_mulVec, ad_mulVec_of_grade_two (normalizedDeviationSum h) _ m, hYSlotDegreeZero]; simp)) h
  refine ⟨exp (ad D.L ℝ Y) *ᵥ J₀, (isPreconnected_range ((continuous_exp_smul_const (ad D.L ℝ Y)).matrix_mulVec
    (continuous_const (y := J₀)))).subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 fun t => (p t).1) ⟨1, by simp⟩,
    by rw [mulVec_mulVec, LT.A.mul_exp_of_intertwine (A.cast_mul_ad Y), mulVec_mulVec], by simpa using (p 1).2, fun z z0 q => ?_⟩
  rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
  conv_lhs => rw [← exp_mulVec_of_mulVec_eq_zero (N := ad D.L ℝ Y) (v := z) (by rw [ad_mul_vec_antisymm, (A.mul_vec_eq_zero_iff_central_grade_zero z0).1 q Y hYMemGradeZero, neg_zero])]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (exp_ad_intertwines_ad Y).killingMatrix2 (exp_mul_exp_neg _)]
theorem matrixCentralizer (h : IsHodgeGenerator D J) (d0 : d ∈ G D ℝ 0) (q : hqMem3 ℝ α *ᵥ d = 0) (a : splitting_map ℝ D.w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ d = 0)
    (b : d ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ d = 0) : d = 0 := by_contra fun z => by
  have := (h.2.1 d d0).2 z ((killing_symm _ _).trans a)
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mul_vec_antisymm J d, (A.mul_vec_eq_zero_iff_central_grade_zero d0).1 q J h.1] at this
  simp [b] at this
theorem ResidueVector (h : IsHodgeGenerator D J) (h' : IsHodgeGenerator D J') (q : hqMem3 ℝ α *ᵥ (J - J') = 0) : ad D.L ℝ (J - J') ^ 3 = -ad D.L ℝ (J - J') := by
  have z := (A.mul_vec_eq_zero_iff_central_grade_zero (sub_mem (S := Submodule ℝ _) h.1 h'.1)).1 q
  have c := congrArg (ad D.L ℝ) (z J h.1)
  have hAdDiffKillsGradeTwo : ∀ s ∈ G D ℝ 2, ad D.L ℝ (J - J') *ᵥ s = 0 := fun s m => by rw [ad_sub, sub_mulVec, h.2.2.2 s m, h'.2.2.2 s m, sub_zero]
  refine matrix_ext_of_mul_vec fun v => ?_
  rw [← exists_scaled_trace_projection (D := D) v]
  simp only [mulVec_add, neg_mulVec, z _ (proj_zero_mul_vec_mem_grade_zero v), hAdDiffKillsGradeTwo _ (rho_inv_mul_rho v)]
  rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec (BinaryPolynomial2 D ℝ *ᵥ v), z _ (proj_zero_mul_vec_mem_grade_zero v), hAdDiffKillsGradeTwo _ (rho_inv_mul_rho v), ← pow_succ]
  rw [ad_bracket_eq_commutator, ad_zero, ad_sub] at c
  have a1 := congrArg (ad D.L ℝ J *ᵥ ·) (h.2.2.1.choose_spec _ (proj_one_mul_vec_mem_grade_one v)).1
  have a2 := (h.2.2.1.choose_spec _ (ad_mem_grade_add (j := 0) h'.1 (proj_one_mul_vec_mem_grade_one v))).1
  have a3 := congrArg (ad D.L ℝ J *ᵥ ·) (h'.2.2.1.choose_spec _ (proj_one_mul_vec_mem_grade_one v)).1
  have hAdAppliedEq := congrArg (ad D.L ℝ J' *ᵥ ·) (h'.2.2.1.choose_spec _ (proj_one_mul_vec_mem_grade_one v)).1
  rw [ad_sub]
  generalize ad D.L ℝ J = X, ad D.L ℝ J' = Y at *
  rw [show (X - Y) ^ (2 + 1) = X * X ^ 2 - (X ^ 2 * Y + X ^ 2 * Y + X ^ 2 * Y) + (X * Y ^ 2 + X * Y ^ 2 + X * Y ^ 2) - Y * Y ^ 2 by
    linear_combination (norm := noncomm_ring) 2 * (X * c) + c * X - 2 * (c * Y) - Y * c]
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, mulVec_neg, mulVec_zero] at *
  linear_combination (norm := module) (4 : ℝ)⁻¹ • (a1 - (3 : ℝ) • a2 + (3 : ℝ) • a3 - hAdAppliedEq)
theorem share_channel_of_mem_component (h : IsHodgeGenerator D J₀) (hIndexJ : J ∈ tailComplementSum D J₀) : shareChannel D α J₀ J := by
  obtain ⟨Q, e⟩ : ∃ Q : SquareMatrix n ℝ, ∀ v x, v ⬝ᵥ Q *ᵥ x = (jNumeratorPoly2 D ℝ *ᵥ v - hqMem3 ℝ β *ᵥ hqMem3 ℝ α *ᵥ v) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x :=
    ⟨(jNumeratorPoly2 D ℝ - hqMem3 ℝ β * hqMem3 ℝ α)ᵀ * killingMatrix2 D.L ℝ, fun v x => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_mulVec, mulVec_mulVec]⟩
  obtain ⟨Λ, l⟩ := ((hqMem3 ℝ α).mulVecLin.prod (Q.mulVecLin.prod (1 - jNumeratorPoly2 D ℝ).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x q => by
      obtain ⟨hAlphaKillsX, hQKillsX, hComplementKillsX⟩ : hqMem3 ℝ α *ᵥ x = 0 ∧ Q *ᵥ x = 0 ∧ (1 - jNumeratorPoly2 D ℝ) *ᵥ x = 0 :=
        ⟨congrArg Prod.fst q, congrArg (·.2.1) q, congrArg (·.2.2) q⟩
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hComplementKillsX
      exact A.matrixCentralizer h (hComplementKillsX ▸ proj_zero_mul_vec_mem_grade_zero x) hAlphaKillsX (by simpa [hQKillsX, A.annihilates_weight_vector, proj_of_mem_grade_zero w0, -mulVec_mulVec] using (e (splitting_map ℝ D.w) x).symm)
        (by simpa [hQKillsX, hAlphaKillsX, ← hComplementKillsX, -mulVec_mulVec] using (e x x).symm))
  let f := fun J => (1 + ad D.L ℝ (Λ (0, Q *ᵥ (J - J₀), 0)) ^ 2).det
  have k : ∀ J ∈ tailComplementSum D J₀, f J ≠ 0 → f J = 1 ∧ shareChannel D α J₀ J := fun J m z => by
    obtain ⟨J', m', q, p⟩ := A.jet_block_map_eq_top h (A.maps_to_hermitian_domain h m)
    have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (tailComplementSum.is_integral_saturated m).1 (tailComplementSum.is_integral_saturated m').1
    have q' : hqMem3 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
    have e1 : Q *ᵥ (J' - J₀) = 0 := dotProduct_self_eq_zero.1 ((e _ _).trans (p.2 _ (sub_mem (proj_zero_mul_vec_mem_grade_zero _) (A.beta_mulVec_mem_grade_zero _))
      (by rw [mulVec_sub, A.alpha_beta_mulVec, mulVec_mulVec, A.alpha_mul_projZero, sub_self])))
    have e2 : Λ (0, Q *ᵥ (J - J₀), 0) = J - J' := (congrArg Λ (Prod.ext q'.symm (Prod.ext
      (show _ = Q *ᵥ (J - J') by rw [← sub_add_sub_cancel J J' J₀, mulVec_add, e1, add_zero])
      (show 0 = (1 - jNumeratorPoly2 D ℝ) *ᵥ (J - J') by rw [sub_mulVec, (proj_of_mem_grade_zero d0).1, one_mulVec, sub_self])))).trans (LinearMap.congr_fun l _)
    simp only [f, e2] at z ⊢
    have hAdDiffZero : ad D.L ℝ (J - J') = 0 := ((isUnit_iff_isUnit_det _).2 z.isUnit).mul_left_eq_zero.1 (by
      linear_combination (norm := noncomm_ring) A.ResidueVector (tailComplementSum.is_integral_saturated m) (tailComplementSum.is_integral_saturated m') q')
    exact ⟨by simp [hAdDiffZero], sub_eq_zero.1 (A.matrixCentralizer h d0 q' (by simp [killing_eq_trace_ad_mul, hAdDiffZero]) (by simp [killing_eq_trace_ad_mul, hAdDiffZero])) ▸ p⟩
  have c : Continuous f := (continuous_const.add (((adLinear D.L ℝ ∘ₗ Λ).continuous_of_finiteDimensional.comp (continuous_const.prodMk
    ((continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).prodMk continuous_const))).pow 2)).matrix_det
  refine (k J hIndexJ fun z => ?_).2
  obtain ⟨J', m, q⟩ := isPreconnected_connectedComponentIn.intermediate_value hIndexJ (mem_connectedComponentIn h) c.continuousOn
    (show (2⁻¹ : ℝ) ∈ _ from ⟨by rw [z]; norm_num, by simp [f, Prod.mk_zero_zero, ad_zero]; norm_num⟩)
  have := (k J' m (by rw [q]; norm_num)).1
  norm_num [q] at this
theorem bij_on_hermitian_domain (h : IsHodgeGenerator D J₀) : BijOn (hqMem3 ℝ α).mulVec (tailComplementSum D J₀) (PureShimura2.hermitianDomain2 L' (hqMem3 ℝ α *ᵥ J₀)) := by
  refine ⟨A.maps_to_hermitian_domain h, fun J m J' m' q => ?_, fun y hy => (A.jet_block_map_eq_top h hy).imp fun _ a => ⟨a.1, a.2.1⟩⟩
  have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (tailComplementSum.is_integral_saturated m).1 (tailComplementSum.is_integral_saturated m').1
  have q' : hqMem3 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
  have k : ∀ z ∈ G D ℝ 0, hqMem3 ℝ α *ᵥ z = 0 → z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (J - J') = 0 := fun z a b => by
    rw [← sub_sub_sub_cancel_right J J' J₀, mulVec_sub, dotProduct_sub, (A.share_channel_of_mem_component h m).2 z a b, (A.share_channel_of_mem_component h m').2 z a b, sub_zero]
  exact sub_eq_zero.1 (A.matrixCentralizer h d0 q' (k _ w0 A.annihilates_weight_vector) (k _ d0 q'))
theorem rank_eq2 : α.rank = m :=
  le_antisymm (rank_le_height α) (by simpa [A.inv] using rank_mul_le_left α β)
end IntegralAdjoints
theorem exists_weight_zero_quotient : existsWeightZeroQuotient := fun _ D J₀ h =>
  let ⟨m, L', α, _, A⟩ := exists_integral_adjoints D
  ⟨⟨m, L', _, A.periodPoints2 h⟩, α, A.rank_eq2, A.hom, fun _ hx => A.mul_vec_eq_zero_iff_central_grade_zero (R := ℚ) hx, rfl, A.bij_on_hermitian_domain h, fun _ hIndexJ z z0 q =>
    (A.share_channel_of_mem_component h hIndexJ).2 _ (map_mem_grade (Rat.castHom ℝ) z0) ((ratCastMatrix_mulVec_ratCastVec α z).trans (funext fun i => by simp [q]))⟩
end MixedShimura3.S
