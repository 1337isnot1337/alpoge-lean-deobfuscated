/- Reading edition
Defines projectors onto the eigenspaces 0, 1, 2 of the adjoint action of a grading
element, proves their compatibility with rational casts and ring maps, and derives bracket
and orthogonality relations.
-/

import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings
import P.PureShimura.S.SubLieAlgebraPeriodDomainReduction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.S
open Matrix PureShimura2 PureShimura2.L
variable {n : ℕ} {D : ActionCompatibilityData n} {L : LieLattice2 n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {a b c : Type}

def hqMem3 (R : Type) [Field R] (A : Matrix a b ℚ) : Matrix a b R := A.map (Rat.cast : ℚ → R)
theorem ratCastMatrix_mul2 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : hqMem3 R (A * B) = hqMem3 R A * hqMem3 R B :=
  Matrix.map_mul (f := Rat.castHom R)
theorem ratCastMatrix_one [DecidableEq a] : hqMem3 R (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem ratCastMatrix_rat (A : Matrix a b ℚ) : hqMem3 ℚ A = A := rfl
theorem ratCastVec_rat (x : Vec2 n ℚ) : splitting_map ℚ x = x := rfl
theorem map_rat_matrix (f : R →+* R') (A : Matrix a b ℚ) : (hqMem3 R A).map f = hqMem3 R' A := Matrix.ext fun _ _ => map_ratCast f _
theorem ringHom_comp_ratCastVec (f : R →+* R') (x : Vec2 n ℚ) : f ∘ splitting_map R x = splitting_map R' x := funext fun _ => map_ratCast f _
theorem ratCastMatrix_mulVec_ratCastVec (A : Matrix a (Fin n) ℚ) (x : Vec2 n ℚ) : hqMem3 R A *ᵥ splitting_map R x = fun i => ((A *ᵥ x) i : R) :=
  funext fun i => ((Rat.castHom R).map_mulVec A x i).symm
theorem ad_map_ringHom (f : R →+* R') (x : Vec2 n R) : (ad L R x).map f = ad L R' (f ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem ratCastMatrix_killing : hqMem3 R (killingMatrix2 L ℚ) = killingMatrix2 L R := by ext; simp [hqMem3, killingMatrix2]
theorem matrix_ext_of_map_dual_eq {M N : Matrix a b R} (h : ∀ φ : R →ₗ[ℚ] ℚ, M.map φ = N.map φ) : M = N := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h φ) i) j)
theorem eq_zero_of_dual_comp {x : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
section
variable (φ : R →ₗ[ℚ] ℚ)
theorem dual_comp_ratCast_mulVec [Fintype b] (A : Matrix a b ℚ) (y : b → R) : φ ∘ (hqMem3 R A *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by simp [hqMem3, mulVec, dotProduct, ← Rat.smul_def]
theorem map_rat_matrix_mul [Fintype b] (A : Matrix a b ℚ) (M : Matrix b c R) : (hqMem3 R A * M).map φ = A * M.map φ := by
  ext; simp [hqMem3, mul_apply, ← Rat.smul_def]
theorem map_dual_mul_ratCast [Fintype b] (M : Matrix a b R) (A : Matrix b c ℚ) : (M * hqMem3 R A).map φ = M.map φ * A := by
  ext; simp [hqMem3, mul_apply, mul_comm (M _ _), ← Rat.smul_def, mul_comm (φ _)]
theorem functional_comp_ad_mulVec (x : Vec2 n R) : (ad L R x).map φ = ad L ℚ (φ ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, mul_comm (x _), ← zsmul_eq_mul, mul_comm (φ _)]
theorem map_dual_smul_ratCast (t : R) (A : Matrix a b ℚ) : (t • hqMem3 R A).map φ = φ t • A := by
  ext; simp [hqMem3, mul_comm t, ← Rat.smul_def, mul_comm (φ _)]
theorem dual_dotProduct_ratCastVec (x : Vec2 n R) (u : Vec2 n ℚ) : φ (x ⬝ᵥ splitting_map R u) = (φ ∘ x) ⬝ᵥ u := by
  simp [dotProduct, splitting_map, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
end

section
variable (D R)
def W : SquareMatrix n R := ad D.L R (splitting_map R D.w)
def jNumeratorPoly2 : SquareMatrix n R := (2 : R)⁻¹ • ((W D R - 1) * (W D R - 2))
def hMulBound6 : SquareMatrix n R := W D R * (2 - W D R)
def BinaryPolynomial2 : SquareMatrix n R := (2 : R)⁻¹ • (W D R * (W D R - 1))
def G (k : ℕ) : Submodule R (Vec2 n R) where
  carrier := inducedMap D.L D.w R k
  add_mem' := fun h h' => (mulVec_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (smul_add _ _ _).symm)
  zero_mem' := (mulVec_zero _).trans (smul_zero _).symm
  smul_mem' := fun t _ h => (mulVec_smul _ _ _).trans ((congrArg (t • ·) h).trans (smul_comm _ _ _))
def slotDegree (x : Vec2 n R) : R := x ⬝ᵥ splitting_map R ((D.w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ D.w)⁻¹ • killingMatrix2 D.L ℚ *ᵥ D.w)
end
theorem mem_grade_iff2 {k : ℕ} {x : Vec2 n R} : x ∈ G D R k ↔ W D R *ᵥ x = (k : R) • x := Iff.rfl
section
variable (f : R →+* R')
theorem mapMatrix_grading : f.mapMatrix (W D R) = W D R' := (ad_map_ringHom f _).trans (by rw [ringHom_comp_ratCastVec, W])
theorem mapMatrix_inv_two_smul (M : SquareMatrix n R) : f.mapMatrix ((2 : R)⁻¹ • M) = (2 : R')⁻¹ • f.mapMatrix M := by ext; simp [map_ofNat]
theorem map_projZero : (jNumeratorPoly2 D R).map f = jNumeratorPoly2 D R' :=
  show f.mapMatrix _ = _ by simp only [jNumeratorPoly2, mapMatrix_inv_two_smul, map_mul, map_sub, map_one, map_ofNat, mapMatrix_grading]
theorem map_projOne : (hMulBound6 D R).map f = hMulBound6 D R' := show f.mapMatrix _ = _ by simp only [hMulBound6, map_mul, map_sub, map_ofNat, mapMatrix_grading]
theorem map_projTwo : (BinaryPolynomial2 D R).map f = BinaryPolynomial2 D R' :=
  show f.mapMatrix _ = _ by simp only [BinaryPolynomial2, mapMatrix_inv_two_smul, map_mul, map_sub, map_one, mapMatrix_grading]
theorem map_mem_grade {k : ℕ} {x : Vec2 n R} (h : x ∈ G D R k) : f ∘ x ∈ G D R' k := funext fun i => by
  have := congrArg f (congrFun (mem_grade_iff2.1 h) i)
  rw [f.map_mulVec] at this
  exact (congrArg (fun M : SquareMatrix n R' => (M *ᵥ f ∘ x) i) (mapMatrix_grading f)).symm.trans (this.trans (by simp))
theorem ringHom_slotDegree (x : Vec2 n R) : f (slotDegree D R x) = slotDegree D R' (f ∘ x) := by rw [slotDegree, f.map_dotProduct, ringHom_comp_ratCastVec, slotDegree]
end
theorem ratCast_projZero : hqMem3 R (jNumeratorPoly2 D ℚ) = jNumeratorPoly2 D R := map_projZero (Rat.castHom R)
theorem ratCast_projOne : hqMem3 R (hMulBound6 D ℚ) = hMulBound6 D R := map_projOne (Rat.castHom R)
theorem ratCast_projTwo : hqMem3 R (BinaryPolynomial2 D ℚ) = BinaryPolynomial2 D R := map_projTwo (Rat.castHom R)
theorem indexWeight : W D R * (W D R - 1) * (W D R - 2) = 0 := by
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_zero, mapMatrix_grading] using
    congrArg (Rat.castHom R).mapMatrix (show W D ℚ * (W D ℚ - 1) * (W D ℚ - 2) = 0 from D.deg)
theorem two_mulVec (x : Vec2 n R) : (2 : SquareMatrix n R) *ᵥ x = (2 : R) • x := by rw [← one_add_one_eq_two, add_mulVec, one_mulVec, two_smul]
theorem proj_sum_eq_one : jNumeratorPoly2 D R + hMulBound6 D R + BinaryPolynomial2 D R = 1 := by
  refine smul_right_injective _ (two_ne_zero : (2 : R) ≠ 0) ?_
  simp only [jNumeratorPoly2, hMulBound6, BinaryPolynomial2, smul_add, smul_inv_smul₀ (two_ne_zero : (2 : R) ≠ 0)]
  simp only [two_smul]
  noncomm_ring
theorem exists_scaled_trace_projection (x : Vec2 n R) : jNumeratorPoly2 D R *ᵥ x + hMulBound6 D R *ᵥ x + BinaryPolynomial2 D R *ᵥ x = x := by rw [← add_mulVec, ← add_mulVec, proj_sum_eq_one, one_mulVec]
theorem proj_zero_mul_vec_mem_grade_zero (x : Vec2 n R) : jNumeratorPoly2 D R *ᵥ x ∈ G D R 0 := by
  rw [mem_grade_iff2, mulVec_mulVec, jNumeratorPoly2, mul_smul_comm, ← mul_assoc, indexWeight]; simp
theorem proj_one_mul_vec_mem_grade_one (x : Vec2 n R) : hMulBound6 D R *ᵥ x ∈ G D R 1 := by
  rw [mem_grade_iff2, mulVec_mulVec, show W D R * hMulBound6 D R = hMulBound6 D R by
    rw [hMulBound6]; linear_combination (norm := noncomm_ring) -indexWeight (D := D) (R := R), Nat.cast_one, one_smul]
theorem rho_inv_mul_rho (x : Vec2 n R) : BinaryPolynomial2 D R *ᵥ x ∈ G D R 2 := by
  rw [mem_grade_iff2, mulVec_mulVec, BinaryPolynomial2, mul_smul_comm, show W D R * (W D R * (W D R - 1)) = 2 * (W D R * (W D R - 1)) by
    linear_combination (norm := noncomm_ring) indexWeight (D := D) (R := R), ← mul_smul_comm, ← mulVec_mulVec, two_mulVec, Nat.cast_ofNat]
variable {x y z : Vec2 n R} {j k : ℕ}
theorem proj_mulVec_of_mem_grade (h : x ∈ G D R k) : jNumeratorPoly2 D R *ᵥ x = (2⁻¹ * ((k - 1) * (k - 2)) : R) • x ∧ hMulBound6 D R *ᵥ x = (k * (2 - k) : R) • x ∧
    BinaryPolynomial2 D R *ᵥ x = (2⁻¹ * (k * (k - 1)) : R) • x := by
  simp only [jNumeratorPoly2, hMulBound6, BinaryPolynomial2, smul_mulVec, ← mulVec_mulVec, sub_mulVec, two_mulVec, one_mulVec, mulVec_sub, mulVec_smul, mem_grade_iff2.1 h]
  refine ⟨?_, ?_, ?_⟩ <;> module
theorem proj_of_mem_grade_zero (h : x ∈ G D R 0) : jNumeratorPoly2 D R *ᵥ x = x ∧ hMulBound6 D R *ᵥ x = 0 ∧ BinaryPolynomial2 D R *ᵥ x = 0 := by simpa using proj_mulVec_of_mem_grade h
theorem projections_of_mem_grade_one (h : x ∈ G D R 1) : jNumeratorPoly2 D R *ᵥ x = 0 ∧ hMulBound6 D R *ᵥ x = x ∧ BinaryPolynomial2 D R *ᵥ x = 0 := by
  have := proj_mulVec_of_mem_grade h; norm_num at this; exact this
theorem projections_of_mem_grade_two (h : x ∈ G D R 2) : jNumeratorPoly2 D R *ᵥ x = 0 ∧ hMulBound6 D R *ᵥ x = 0 ∧ BinaryPolynomial2 D R *ᵥ x = x := by
  have := proj_mulVec_of_mem_grade h; norm_num at this; exact this
theorem ad_mem_grade_add (h : x ∈ G D R j) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R (j + k) := by
  rw [mem_grade_iff2] at *
  rw [W, base_scale_input, ← W, h, h', ad_smul, smul_mulVec, mulVec_smul, Nat.cast_add, add_smul]
theorem eq_zero_of_mem_grade_add_three (h : x ∈ G D R (k + 3)) : x = 0 := by
  have := congrArg (· *ᵥ x) (indexWeight (D := D) (R := R))
  simp only [← mulVec_mulVec, sub_mulVec, two_mulVec, one_mulVec, mulVec_sub, mulVec_smul, mem_grade_iff2.1 h, zero_mulVec] at this
  have e : (((k + 3) * (k + 2) * (k + 1) : ℕ) : R) • x = 0 := by rw [← this]; push_cast; module
  exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (by positivity))
theorem ad_mulVec_eq_zero (h : x ∈ G D R 1) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := ad_mem_grade_add h h'; eq_zero_of_mem_grade_add_three (k := 0) this
theorem ad_grade_two_one_eq_zero (h : x ∈ G D R 2) (h' : y ∈ G D R 1) : ad D.L R x *ᵥ y = 0 := have := ad_mem_grade_add h h'; eq_zero_of_mem_grade_add_three (k := 0) this
theorem ad_grade_two_two_eq_zero (h : x ∈ G D R 2) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := ad_mem_grade_add h h'; eq_zero_of_mem_grade_add_three (k := 1) this
theorem w0 : splitting_map R D.w ∈ G D R 0 := by rw [mem_grade_iff2, W, ad_mulVec_self]; simp
theorem ad_mulVec_grading_vector (h : x ∈ G D R k) : ad D.L R x *ᵥ splitting_map R D.w = -((k : R) • x) := by rw [ad_mul_vec_antisymm, ← W, mem_grade_iff2.1 h]
theorem uniqueness_of_components (h0 : x ∈ G D R 0) (h1 : y ∈ G D R 1) (h2 : z ∈ G D R 2) :
    jNumeratorPoly2 D R *ᵥ (x + y + z) = x ∧ hMulBound6 D R *ᵥ (x + y + z) = y ∧ BinaryPolynomial2 D R *ᵥ (x + y + z) = z := by
  simp [mulVec_add, proj_of_mem_grade_zero h0, projections_of_mem_grade_one h1, projections_of_mem_grade_two h2]
theorem minimalBreakpoints (x y : Vec2 n R) : jNumeratorPoly2 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (jNumeratorPoly2 D R *ᵥ x) *ᵥ jNumeratorPoly2 D R *ᵥ y ∧
    hMulBound6 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (jNumeratorPoly2 D R *ᵥ x) *ᵥ hMulBound6 D R *ᵥ y + ad D.L R (hMulBound6 D R *ᵥ x) *ᵥ jNumeratorPoly2 D R *ᵥ y ∧
    BinaryPolynomial2 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (jNumeratorPoly2 D R *ᵥ x) *ᵥ BinaryPolynomial2 D R *ᵥ y + ad D.L R (hMulBound6 D R *ᵥ x) *ᵥ hMulBound6 D R *ᵥ y +
      ad D.L R (BinaryPolynomial2 D R *ᵥ x) *ᵥ jNumeratorPoly2 D R *ᵥ y := by
  have := uniqueness_of_components (ad_mem_grade_add (proj_zero_mul_vec_mem_grade_zero (D := D) x) (proj_zero_mul_vec_mem_grade_zero y)) (add_mem (ad_mem_grade_add (proj_zero_mul_vec_mem_grade_zero x) (proj_one_mul_vec_mem_grade_one y)) (ad_mem_grade_add (proj_one_mul_vec_mem_grade_one x) (proj_zero_mul_vec_mem_grade_zero y)))
    (add_mem (add_mem (ad_mem_grade_add (proj_zero_mul_vec_mem_grade_zero x) (rho_inv_mul_rho y)) (ad_mem_grade_add (proj_one_mul_vec_mem_grade_one x) (proj_one_mul_vec_mem_grade_one y))) (ad_mem_grade_add (rho_inv_mul_rho x) (proj_zero_mul_vec_mem_grade_zero y)))
  refine (?_ : _ = ad D.L R x *ᵥ y) ▸ this
  conv_rhs => rw [← exists_scaled_trace_projection (D := D) x, ← exists_scaled_trace_projection (D := D) y]
  simp only [ad_add, add_mulVec, mulVec_add (ad _ _ _), ad_mulVec_eq_zero (proj_one_mul_vec_mem_grade_one x) (rho_inv_mul_rho y), ad_grade_two_one_eq_zero (rho_inv_mul_rho x) (proj_one_mul_vec_mem_grade_one y), ad_grade_two_two_eq_zero (rho_inv_mul_rho x) (rho_inv_mul_rho y)]
  abel
theorem matrix_ext_of_mul_vec [Fintype b] [DecidableEq b] {M N : Matrix a b R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem projZero_idempotent : jNumeratorPoly2 D R * jNumeratorPoly2 D R = jNumeratorPoly2 D R := matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, (proj_of_mem_grade_zero (proj_zero_mul_vec_mem_grade_zero v)).1]
theorem projZero_mul_ad (x : Vec2 n R) : jNumeratorPoly2 D R * ad D.L R x = ad D.L R (jNumeratorPoly2 D R *ᵥ x) * jNumeratorPoly2 D R :=
  matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, (minimalBreakpoints x v).1, mulVec_mulVec]
theorem projZero_ad_projZero (x : Vec2 n R) : jNumeratorPoly2 D R * ad D.L R x * jNumeratorPoly2 D R = jNumeratorPoly2 D R * ad D.L R x := by rw [projZero_mul_ad, mul_assoc, projZero_idempotent]
theorem exists_parity_vector : killingMatrix2 D.L R * W D R = 0 := by
  have e : (W D R)ᵀ * killingMatrix2 D.L R = -(killingMatrix2 D.L R * W D R) := ad_transpose_killing _
  have d := indexWeight (D := D) (R := R)
  have d' := congrArg transpose d
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_ofNat, transpose_zero] at d'
  generalize (W D R)ᵀ = V at *
  generalize W D R = U, killingMatrix2 D.L R = K at *
  have h : K * U * (U + 1) * (U + 2) = 0 := by
    linear_combination (norm := noncomm_ring) (V - 2) * (V - 1) * e - (V - 2) * e * U + e * (U + 1) * U - d' * K
  refine smul_right_injective _ (by norm_num : (12 : R) ≠ 0) ?_
  have q : ∀ M : SquareMatrix n R, (12 : R) • M = 12 * M := fun M => by
    rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [q]
  linear_combination (norm := noncomm_ring) (h - K * d) * (3 - U) + 6 * (K * d)
theorem ad_orthogonal_grading_vector (x y : Vec2 n R) : (ad D.L R x *ᵥ y) ⬝ᵥ killingMatrix2 D.L R *ᵥ splitting_map R D.w = 0 := by
  rw [killing_ad_mulVec_left, ad_mul_vec_antisymm, ← W, mulVec_neg, mulVec_mulVec, exists_parity_vector]; simp
theorem weight_eq_killing_quotient (x : Vec2 n R) : slotDegree D R x = (splitting_map R D.w ⬝ᵥ killingMatrix2 D.L R *ᵥ splitting_map R D.w)⁻¹ * (x ⬝ᵥ killingMatrix2 D.L R *ᵥ splitting_map R D.w) := by
  rw [← ratCastMatrix_killing, ratCastMatrix_mulVec_ratCastVec]; simp [slotDegree, splitting_map, dotProduct, Finset.mul_sum, mul_left_comm]
theorem slotDegree_ad_eq_zero (x y : Vec2 n R) : slotDegree D R (ad D.L R x *ᵥ y) = 0 := by rw [weight_eq_killing_quotient, ad_orthogonal_grading_vector, mul_zero]
theorem slotDegree_of_positive_grade (h : x ∈ G D R (k + 1)) : slotDegree D R x = 0 := by
  have := slotDegree_ad_eq_zero (D := D) (splitting_map R D.w) x
  rw [← W, mem_grade_iff2.1 h, slotDegree, smul_dotProduct, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
def IsWeightNormalized (D : ActionCompatibilityData n) : Prop := D.w = 0 ∨ slotDegree D ℚ D.w = 1
theorem normalizedDeviationSum {J : Vec2 n ℝ} (h : IsHodgeGenerator D J) : IsWeightNormalized D := by
  by_contra! c
  rw [IsWeightNormalized, not_or] at c
  have e : splitting_map ℝ D.w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ splitting_map ℝ D.w = 0 := by
    by_contra e
    exact c.2 ((Rat.castHom ℝ).injective (((ringHom_slotDegree _ _).trans (weight_eq_killing_quotient _)).trans ((inv_mul_cancel₀ e).trans (map_one _).symm)))
  have := (h.2.1 _ w0).2 (fun z => c.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun z i))) e
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mulVec_grading_vector h.1] at this
  simp [e] at this
theorem leadingSubstitution (h : D.w = 0) (x : Vec2 n R) : x ∈ G D R 0 := by
  rw [mem_grade_iff2, W, h, show splitting_map R (0 : Vec2 n ℚ) = 0 from funext fun _ => Rat.cast_zero, ad_zero]; simp
theorem traceOrthogonal (h : IsWeightNormalized D) (x : Vec2 n R) : (x - slotDegree D R x • splitting_map R D.w) ⬝ᵥ killingMatrix2 D.L R *ᵥ splitting_map R D.w = 0 := by
  obtain h | h := h
  · rw [h, show splitting_map R (0 : Vec2 n ℚ) = 0 from funext fun _ => Rat.cast_zero]; simp
  · have e := ((ringHom_slotDegree (Rat.castHom R) _).trans (weight_eq_killing_quotient _)).symm.trans ((congrArg _ h).trans (map_one _))
    rw [sub_dotProduct, smul_dotProduct, weight_eq_killing_quotient, smul_eq_mul]
    change _ * (splitting_map R D.w ⬝ᵥ _) = 1 at e
    linear_combination -(x ⬝ᵥ killingMatrix2 D.L R *ᵥ splitting_map R D.w) * e
theorem ad_mul_projTwo (h : IsWeightNormalized D) (x : Vec2 n R) : ad D.L R x * BinaryPolynomial2 D R = (2 * slotDegree D R x) • BinaryPolynomial2 D R := matrix_ext_of_map_dual_eq fun φ => by
  rw [← ratCast_projTwo, map_dual_mul_ratCast, map_dual_smul_ratCast, functional_comp_ad_mulVec, two_mul, map_add, slotDegree, dual_dotProduct_ratCastVec, ← two_mul]
  generalize φ ∘ x = u
  refine matrix_ext_of_mul_vec fun v => ?_
  have := D.lieCenter _ (sub_mem (proj_zero_mul_vec_mem_grade_zero (D := D) u) ((G D ℚ 0).smul_mem _ w0)) (traceOrthogonal h (jNumeratorPoly2 D ℚ *ᵥ u)) _ (rho_inv_mul_rho v)
  rw [ad_sub, ad_smul, sub_mulVec, smul_mulVec, ← W, mem_grade_iff2.1 (rho_inv_mul_rho v), sub_eq_zero] at this
  change _ = ((2 * slotDegree D ℚ u) • _) *ᵥ v
  conv_lhs => rw [← exists_scaled_trace_projection (D := D) u]
  conv_rhs => rw [← exists_scaled_trace_projection (D := D) u]
  rw [← mulVec_mulVec, ad_add, ad_add, add_mulVec, add_mulVec, this, ad_mulVec_eq_zero (proj_one_mul_vec_mem_grade_one u) (rho_inv_mul_rho v), ad_grade_two_two_eq_zero (rho_inv_mul_rho u) (rho_inv_mul_rho v),
    slotDegree, slotDegree, add_dotProduct, add_dotProduct, ← slotDegree, ← slotDegree, ← slotDegree, slotDegree_of_positive_grade (proj_one_mul_vec_mem_grade_one u), slotDegree_of_positive_grade (rho_inv_mul_rho u), smul_mulVec]
  module
theorem ad_mulVec_of_grade_two (h : IsWeightNormalized D) (x : Vec2 n R) (m : y ∈ G D R 2) : ad D.L R x *ᵥ y = (2 * slotDegree D R x) • y := by
  rw [← (projections_of_mem_grade_two m).2.2, mulVec_mulVec, ad_mul_projTwo h, smul_mulVec]
end MixedShimura3.S
