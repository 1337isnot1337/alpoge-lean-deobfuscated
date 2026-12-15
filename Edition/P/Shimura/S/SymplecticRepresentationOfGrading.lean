/- Reading edition
Builds a symbol datum splitting the degree-one part into symplectic blocks and defines a
linear map into block matrices, proving it preserves brackets and commutes with ring maps.
-/

import P.Shimura.L.LeviQuotientHermitianDomains

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.S
open Matrix PureShimura2 PureShimura2.L
open Siegel2 (SymplecticIndex MatrixFamily IsInfinitesimallySymplectic)
open MixedShimura2 (toSubmodule2 scaledBoxBudget IsPowerProductForm ReducedFourVertexData LieBlockAlgebraStatement)
variable {n g r : ℕ} {D : ActionCompatibilityData n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R']

variable (D R) in
def productCoeff (χ : Vec2 n ℚ) : SquareMatrix n R := -((hMulBound6 D R)ᵀ * (of fun a => splitting_map R χ ᵥ* (D.L.c a).map Int.cast) * hMulBound6 D R)
theorem ratCast_pairingForm (χ : Vec2 n ℚ) : hqMem3 R (productCoeff D ℚ χ) = productCoeff D R χ := by
  rw [productCoeff, productCoeff, ← ratCast_projOne (R := R)]; ext; simp [hqMem3, mul_apply, vecMul, dotProduct, splitting_map]
theorem pairingForm_dotProduct (χ : Vec2 n ℚ) (u v : Vec2 n R) : u ⬝ᵥ productCoeff D R χ *ᵥ v = -(splitting_map R χ ⬝ᵥ ad D.L R (hMulBound6 D R *ᵥ u) *ᵥ hMulBound6 D R *ᵥ v) := by
  rw [productCoeff, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad, sum_mulVec,
    dotProduct_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec]; rfl)
theorem map_symplecticJ (f : R →+* R') : (J (Fin g) R).map f = J (Fin g) R' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem ringHom_symplecticJ_apply (f : R →+* R') (i j) : f (J (Fin g) R i j) = J (Fin g) R' i j := congrFun (congrFun (map_symplecticJ f) i) j
theorem map_blockMatrix (f : R →+* R') (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R) :
    (toSubmodule2 c a v S).map f = toSubmodule2 (f c) (a.map f) (v.map f) (S.map f) := by
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (MixedShimura2.e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (MixedShimura2.e3 g r).surjective j <;>
    simp [toSubmodule2, MixedShimura2.matrixBlock, ringHom_symplecticJ_apply, mul_apply, one_apply, apply_ite f]
theorem map_symplectic_bracket (f : R →+* R') (p q : IsPowerProductForm g r R) : (scaledBoxBudget p q).map f = scaledBoxBudget (p.map f) (q.map f) := by
  ext; simp [scaledBoxBudget, ringHom_symplecticJ_apply, mul_apply]
theorem slotDegree_projZero (x : Vec2 n R) : slotDegree D R (jNumeratorPoly2 D R *ᵥ x) = slotDegree D R x := by
  conv_rhs => rw [← exists_scaled_trace_projection (D := D) x, slotDegree, add_dotProduct, add_dotProduct, ← slotDegree, ← slotDegree, ← slotDegree, slotDegree_of_positive_grade (proj_one_mul_vec_mem_grade_one x), slotDegree_of_positive_grade (rho_inv_mul_rho x), add_zero, add_zero]

structure depth4 (D : ActionCompatibilityData n) (g r : ℕ) where
  χ : Fin r → Vec2 n ℚ
  E : Fin r → Matrix (SymplecticIndex g) (Fin n) ℚ
  F : Fin r → Matrix (Fin n) (SymplecticIndex g) ℚ
  one : ∑ j, E j * F j = 1
  hEqOfFEq : ∀ i j, F i * E j = if i = j then hMulBound6 D ℚ else 0
  coordForm : ∀ i j, (E i)ᵀ * J (Fin g) ℚ * E j = if i = j then productCoeff D ℚ (χ j) else 0
theorem exists_symbol_of_positive {J₀ : Vec2 n ℝ} (h : IsHodgeGenerator D J₀) (χ : Fin r → Vec2 n ℚ) (p : ∀ j, ArithmeticCompatibleForms D J₀ (splitting_map ℝ (χ j))) :
    ∃ g, ∃ k : depth4 D g r, k.χ = χ := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → Vec2 n ℚ) →ₗ[ℚ] (Fin r → Vec2 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ productCoeff D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (productCoeff D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (hMulBound6 D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, proj_one_mul_vec_mem_grade_one]
  obtain ⟨g, b, hGSpec, hBSpec, hFamilyAux⟩ := exists_symplectic_basis_of_nondegenerate2 B (fun u v => by
      simp only [hB, pairingForm_dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [ad_mul_vec_antisymm, dotProduct_neg])
    (Submodule.pi Set.univ fun _ => G D ℚ 1) fun v m q => funext fun j => by_contra fun z => by
      have e : productCoeff D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (productCoeff D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, pairingForm_dotProduct, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one _)).2.1] at this
        rwa [pairingForm_dotProduct])
      have m' : splitting_map ℝ (v j) ∈ G D ℝ 1 := map_mem_grade (Rat.castHom ℝ) (m j trivial)
      have := pairingForm_dotProduct (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ splitting_map ℝ (v j)) (splitting_map ℝ (v j))
      rw [← ratCast_pairingForm, ratCastMatrix_mulVec_ratCastVec, e, (projections_of_mem_grade_one m').2.1, (projections_of_mem_grade_one (ad_mem_grade_add (j := 0) h.1 m')).2.1, ad_mul_vec_antisymm (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, f1, f2, hMatrixFamilySpec⟩ : ∃ F : Fin r → Matrix (Fin n) (SymplecticIndex g) ℚ, (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ productCoeff D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (productCoeff D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (hGSpec i j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← hBSpec, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, productCoeff D ℚ (χ j) * hMulBound6 D ℚ = productCoeff D ℚ (χ j) ∧ (hMulBound6 D ℚ)ᵀ * productCoeff D ℚ (χ j) = productCoeff D ℚ (χ j) := fun j =>
    ⟨matrix_ext_of_dot_mul_vec fun u v => by rw [← mulVec_mulVec, pairingForm_dotProduct, pairingForm_dotProduct, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one _)).2.1], matrix_ext_of_dot_mul_vec fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, pairingForm_dotProduct, pairingForm_dotProduct, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one _)).2.1]⟩
  have hJMulNegJ : ∀ M : Matrix (SymplecticIndex g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have hEqOfFEq : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * productCoeff D ℚ (χ j))) = if i = j then hMulBound6 D ℚ else 0 := fun i j => matrix_ext_of_mul_vec fun v => by
    have := congrFun (hFamilyAux ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * productCoeff D ℚ (χ j))) *ᵥ v) - Pi.single j (hMulBound6 D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => Vec2 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, hMatrixFamilySpec, mulVec_mulVec, hJMulNegJ, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * productCoeff D ℚ (χ j)), F, ?_, hEqOfFEq, fun i j => ?_⟩, rfl⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, hMatrixFamilySpec, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, hJMulNegJ, ← Matrix.mul_assoc, ← transpose_mul, hEqOfFEq]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]

namespace depth4
variable (k : depth4 D g r) {x y : Vec2 n R} {i j : Fin r}
theorem sum_e_mul_vec_f_mul_vec (u : SymplecticIndex g → R) : ∑ j, hqMem3 R (k.E j) *ᵥ hqMem3 R (k.F j) *ᵥ u = u := by
  have := congrArg (Rat.castHom R).mapMatrix k.one
  rw [map_sum, map_one] at this
  simp only [mulVec_mulVec, ← ratCastMatrix_mul2]
  rw [← sum_mulVec]
  exact (congrArg (· *ᵥ u) this).trans (one_mulVec u)
theorem F_E_mulVec (x : Vec2 n R) : hqMem3 R (k.F i) *ᵥ hqMem3 R (k.E j) *ᵥ x = if i = j then hMulBound6 D R *ᵥ x else 0 := by
  rw [mulVec_mulVec, ← ratCastMatrix_mul2, k.hEqOfFEq]
  split_ifs
  exacts [by rw [ratCast_projOne], by simp [hqMem3]]
theorem E_symplectic_E_dotProduct (x y : Vec2 n R) : (hqMem3 R (k.E i) *ᵥ x) ⬝ᵥ J (Fin g) R *ᵥ hqMem3 R (k.E j) *ᵥ y =
    if i = j then -(splitting_map R (k.χ j) ⬝ᵥ ad D.L R (hMulBound6 D R *ᵥ x) *ᵥ hMulBound6 D R *ᵥ y) else 0 := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← map_symplecticJ (Rat.castHom R)]
  change x ⬝ᵥ (hqMem3 R (k.E i)ᵀ * hqMem3 R _ * _) *ᵥ y = _
  rw [← ratCastMatrix_mul2, ← ratCastMatrix_mul2, k.coordForm]
  split_ifs
  exacts [by rw [ratCast_pairingForm, pairingForm_dotProduct], by simp [hqMem3]]
theorem e_mul_vec_proj_one (x : Vec2 n R) : hqMem3 R (k.E j) *ᵥ hMulBound6 D R *ᵥ x = hqMem3 R (k.E j) *ᵥ x := by
  rw [← k.sum_e_mul_vec_f_mul_vec (_ *ᵥ x), Finset.sum_eq_single j (fun i _ e => by simp [k.F_E_mulVec, e, -mulVec_mulVec]) (by simp), k.F_E_mulVec, ite_eq_left rfl]
theorem f_mul_vec_mem_grade_one (u : SymplecticIndex g → R) : hqMem3 R (k.F j) *ᵥ u ∈ G D R 1 := by
  rw [← k.sum_e_mul_vec_f_mul_vec u, mulVec_sum]
  exact sum_mem fun i _ => by rw [k.F_E_mulVec]; split_ifs; exacts [proj_one_mul_vec_mem_grade_one _, zero_mem _]
theorem ext1 {M N : MatrixFamily g R} (h : ∀ j, ∀ v ∈ G D R 1, M *ᵥ hqMem3 R (k.E j) *ᵥ v = N *ᵥ hqMem3 R (k.E j) *ᵥ v) : M = N := matrix_ext_of_mul_vec fun u => by
  rw [← k.sum_e_mul_vec_f_mul_vec u, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => h j _ (k.f_mul_vec_mem_grade_one u)
section
variable (R)
def a : Vec2 n R →ₗ[R] MatrixFamily g R where
  toFun x := ∑ j, hqMem3 R (k.E j) * ad D.L R x * hqMem3 R (k.F j) - slotDegree D R x • 1
  map_add' x y := by simp only [ad_add, slotDegree, add_dotProduct, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c x := by simp [ad_smul, slotDegree, smul_sub, Finset.smul_sum, mul_smul]
def v : Vec2 n R →ₗ[R] IsPowerProductForm g r R where
  toFun x := of fun i j => (hqMem3 R (k.E j) *ᵥ x) i
  map_add' x y := by ext; simp [mulVec_add]
  map_smul' c x := by ext; simp [mulVec_smul]
def s : Vec2 n R →ₗ[R] ReducedFourVertexData r R where
  toFun x := diagonal fun j => 2 * splitting_map R (k.χ j) ⬝ᵥ BinaryPolynomial2 D R *ᵥ x
  map_add' x y := by simp [mulVec_add, mul_add]
  map_smul' c x := by ext; simp [mulVec_smul, diagonal_apply, mul_left_comm]
def ρ₀ (x : Vec2 n R) : MatrixFamily (g + r) R := toSubmodule2 (-slotDegree D R x) (k.a R x) (k.v R x) (k.s R x)
end
theorem ratio_scalar_descends (M : LieBlockAlgebraStatement) (x y : Vec2 n R) (t : R) : k.ρ₀ R (x + t • y) = k.ρ₀ R x + t • k.ρ₀ R y := by
  simp only [ρ₀, ((M g r).1 R _ _ _ _ _ _ _ _ _).1, map_add, map_smul, slotDegree, add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add, mul_neg]
variable (R) in
def ρ (M : LieBlockAlgebraStatement) : Vec2 n R →ₗ[R] MatrixFamily (g + r) R where
  toFun := k.ρ₀ R
  map_add' x y := by simpa using k.ratio_scalar_descends M x y 1
  map_smul' c x := by simpa [show k.ρ₀ R 0 = 0 by simpa using k.ratio_scalar_descends M 0 0 (1 : R)] using k.ratio_scalar_descends M 0 x c
theorem a_mul_vec_e_mul_vec (x : Vec2 n R) (h : y ∈ G D R 1) :
    k.a R x *ᵥ hqMem3 R (k.E j) *ᵥ y = hqMem3 R (k.E j) *ᵥ ad D.L R (jNumeratorPoly2 D R *ᵥ x) *ᵥ y - slotDegree D R x • hqMem3 R (k.E j) *ᵥ y := by
  change (_ - _ : MatrixFamily g R) *ᵥ _ = _
  rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single j (fun i _ e => by
    rw [← mulVec_mulVec, k.F_E_mulVec, ite_eq_right e, mulVec_zero]) (by simp), ← mulVec_mulVec, k.F_E_mulVec, ite_eq_left rfl, ← mulVec_mulVec,
    (projections_of_mem_grade_one h).2.1, ← k.e_mul_vec_proj_one, (minimalBreakpoints x y).2.1, (projections_of_mem_grade_one h).1, (projections_of_mem_grade_one h).2.1, mulVec_zero, add_zero]
theorem invariant_under_grade_zero_projection (x : Vec2 n R) : k.a R (jNumeratorPoly2 D R *ᵥ x) = k.a R x := k.ext1 fun _ _ h => by rw [k.a_mul_vec_e_mul_vec _ h, k.a_mul_vec_e_mul_vec _ h, slotDegree_projZero, (proj_of_mem_grade_zero (proj_zero_mul_vec_mem_grade_zero x)).1]
theorem v_proj_one (x : Vec2 n R) : k.v R (hMulBound6 D R *ᵥ x) = k.v R x := Matrix.ext fun i _ => congrFun (k.e_mul_vec_proj_one x) i
theorem ad_period_on_grade_two (x : Vec2 n R) : k.s R (BinaryPolynomial2 D R *ᵥ x) = k.s R x := congrArg diagonal (by rw [(projections_of_mem_grade_two (rho_inv_mul_rho x)).2.2])
theorem blockA_mem_symplectic (w : IsWeightNormalized D) (x : Vec2 n R) : IsInfinitesimallySymplectic (k.a R x) := k.ext1 fun j y h => dotProduct_eq _ _ fun u => by
  rw [← k.sum_e_mul_vec_f_mul_vec u, dotProduct_sum, zero_mulVec, zero_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  have m := k.f_mul_vec_mem_grade_one (j := i) u
  rw [dotProduct_comm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec, vecMul_transpose, k.a_mul_vec_e_mul_vec _ h,
    k.a_mul_vec_e_mul_vec _ m]
  have := congrArg (splitting_map R (k.χ j) ⬝ᵥ ·) ((base_scale_input _ _ _).symm.trans (ad_mulVec_of_grade_two w (jNumeratorPoly2 D R *ᵥ x) (ad_mem_grade_add m h)))
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_add, k.E_symplectic_E_dotProduct, slotDegree_projZero,
    (projections_of_mem_grade_one h).2.1, (projections_of_mem_grade_one m).2.1, (projections_of_mem_grade_one (ad_mem_grade_add (proj_zero_mul_vec_mem_grade_zero x) h)).2.1, (projections_of_mem_grade_one (ad_mem_grade_add (proj_zero_mul_vec_mem_grade_zero x) m)).2.1, smul_eq_mul] at this ⊢
  split_ifs
  exacts [by linear_combination -this, by simp]
theorem blockA_ad_eq_commutator (x y : Vec2 n R) : k.a R (ad D.L R x *ᵥ y) = k.a R x * k.a R y - k.a R y * k.a R x := k.ext1 fun j u h => by
  simp only [sub_mulVec, ← mulVec_mulVec, k.a_mul_vec_e_mul_vec _ h, mulVec_sub, mulVec_smul, k.a_mul_vec_e_mul_vec _ (ad_mem_grade_add (proj_zero_mul_vec_mem_grade_zero _) h), slotDegree_ad_eq_zero, (minimalBreakpoints x y).1, ad_bracket_eq_commutator]
  module
theorem blockV_ad_eq (x y : Vec2 n R) : k.v R (ad D.L R x *ᵥ y) =
    k.a R x * k.v R y - k.a R y * k.v R x + -slotDegree D R y • k.v R x - -slotDegree D R x • k.v R y := Matrix.ext fun i j => congrFun (show
      hqMem3 R (k.E j) *ᵥ ad D.L R x *ᵥ y = k.a R x *ᵥ hqMem3 R (k.E j) *ᵥ y - k.a R y *ᵥ hqMem3 R (k.E j) *ᵥ x + -slotDegree D R y • hqMem3 R (k.E j) *ᵥ x -
        -slotDegree D R x • hqMem3 R (k.E j) *ᵥ y by
    rw [← k.e_mul_vec_proj_one, ← k.e_mul_vec_proj_one x, ← k.e_mul_vec_proj_one y, k.a_mul_vec_e_mul_vec _ (proj_one_mul_vec_mem_grade_one _), k.a_mul_vec_e_mul_vec _ (proj_one_mul_vec_mem_grade_one _), (minimalBreakpoints x y).2.1, ad_mul_vec_antisymm (hMulBound6 D R *ᵥ x), mulVec_add, mulVec_neg]
    module) i
theorem s_ad_mul_vec (w : IsWeightNormalized D) (x y : Vec2 n R) : k.s R (ad D.L R x *ᵥ y) =
    scaledBoxBudget (k.v R x) (k.v R y) + (2 * -slotDegree D R y) • k.s R x - (2 * -slotDegree D R x) • k.s R y := Matrix.ext fun i j => by
  have e : ∀ x y, ((k.v R x)ᵀ * J (Fin g) R * k.v R y) i j = _ := fun x y =>
    (congrFun (congrFun (Matrix.mul_assoc _ _ _) i) j).trans (k.E_symplectic_E_dotProduct x y)
  simp only [scaledBoxBudget, s, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, e, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply,
    (minimalBreakpoints x y).2.2, ad_mul_vec_antisymm (BinaryPolynomial2 D R *ᵥ x), ad_mul_vec_antisymm (hMulBound6 D R *ᵥ y), ad_mulVec_of_grade_two w _ (rho_inv_mul_rho _), slotDegree_projZero, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  split_ifs with c
  exacts [by subst c; ring, by simp]
theorem rho_ad_eq_commutator (M : LieBlockAlgebraStatement) (w : IsWeightNormalized D) (x y : Vec2 n R) : k.ρ R M (ad D.L R x *ᵥ y) = k.ρ R M x * k.ρ R M y - k.ρ R M y * k.ρ R M x := by
  refine Eq.trans ?_ (((M g r).1 R _ _ 0 _ _ _ _ _ _).2.2.2.2 (k.blockA_mem_symplectic w x) (k.blockA_mem_symplectic w y)).symm
  rw [← k.blockA_ad_eq_commutator, ← k.blockV_ad_eq, ← k.s_ad_mul_vec w, ← neg_zero, ← slotDegree_ad_eq_zero (D := D) x y]; rfl
variable (f : R →+* R')
theorem map_blockA (x : Vec2 n R) : (k.a R x).map f = k.a R' (f ∘ x) := by
  change f.mapMatrix (_ - _) = _ - _
  rw [map_sub, map_sum, ← ringHom_slotDegree]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [← map_rat_matrix f, ← map_rat_matrix f, ← ad_map_ringHom, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · ext; simp [one_apply, apply_ite f]
theorem map_blockV (x : Vec2 n R) : (k.v R x).map f = k.v R' (f ∘ x) :=
  Matrix.ext fun i j => (f.map_mulVec _ x i).trans (by rw [map_rat_matrix]; rfl)
theorem map_blockS (x : Vec2 n R) : (k.s R x).map f = k.s R' (f ∘ x) := (diagonal_map f.map_zero).trans (congrArg diagonal (funext fun j => by
  rw [map_mul, map_ofNat, f.map_dotProduct, ringHom_comp_ratCastVec, ← map_projTwo f, ← funext (f.map_mulVec _ x)]; rfl))
theorem sum_single_rho (M : LieBlockAlgebraStatement) (x : Vec2 n R) : ∑ i, x i • hqMem3 R (k.ρ ℚ M (Pi.single i 1)) = k.ρ R M x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← show Rat.castHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by by_cases e : j = i <;> simp [e]]
  exact congrArg _ ((map_blockMatrix (Rat.castHom R) _ _ _ _).trans (by rw [map_neg, ringHom_slotDegree, map_blockA, map_blockV, map_blockS]; rfl))
end depth4
end MixedShimura3.S
