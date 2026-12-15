/- Reading edition
Converts a projection on vectorized matrices into a rational algebra projection and uses
block commutation and denominator clearing to establish congruence properties.
-/

import P.AdditionalResults.M.MatrixCastsAndTensorPairingBounds

set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def flattenedMulVecMap {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ flattenMatrix x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (flattenMatrix x) (flattenMatrix y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (flattenMatrix x)) (i, j)

omit [DecidableEq ι] in
theorem flatten_real_matrix_action (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : flattenMatrix (realMatrix (flattenedMulVecMap P x)) = realMatrix P *ᵥ flattenMatrix (realMatrix x) := by
  ext p
  simp [flattenMatrix, realMatrix, flattenedMulVecMap, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem intMatrixToRat_matrix_action (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : queryKey (flattenedMulVecMap P x) = flattenedMulVecMap (queryKey P) (queryKey x) := by
  ext i j
  simp [flattenMatrix, queryKey, flattenedMulVecMap, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem smul_matrix_action (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : flattenedMulVecMap (c • P) x = c • flattenedMulVecMap P x := by
  ext i j
  exact congrFun (smul_mulVec c P (flattenMatrix x)) (i, j)

omit [DecidableEq ι] in
theorem exists_integral_matrix_multiple (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = queryKey z := by
  classical
  have h : ∀ i j, ∃ z : ℤ, ((∏ p : ι × ι, (x p.1 p.2).den : ℕ) : ℚ) * x i j = z := fun i j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι => (x p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨m * (x i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using h
  exact ⟨_, of z, Finset.prod_pos fun p _ => Rat.den_pos _, Matrix.ext hz⟩

def shiftedVertexProduct {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem matrix_action_eq_sum_blocks (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    flattenedMulVecMap P x i' j' = ∑ j, (shiftedVertexProduct P j' j * x) i' j := by
  simp only [flattenedMulVecMap, shiftedVertexProduct, flattenMatrix, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem commute_block_of_blockDiagonal {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : rowSchedule J * P = P * rowSchedule J) (j' j : ι) :
    J * shiftedVertexProduct P j' j = shiftedVertexProduct P j' j * J := by
  ext i' i
  simpa [rowSchedule, shiftedVertexProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem hEstimate12 (thetaTensorPowerProperties_holds : ThetaTensorPowerProperties) (r1 : hSizeBound8) (e1 : hKPow) : hEAux7 := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C hCond hE hAux hSide env => ?_⟩
  obtain ⟨W, ⟨⟨hWProp, hWSpec, -⟩, -⟩, hMinimal⟩ := env.least
  obtain ⟨P, p1, p2, hPSpec, hPBound, hPProp⟩ := e1 _ _ W X ((thetaTensorPowerProperties_holds ι E J 0).2.1 hCond) ((thetaTensorPowerProperties_holds ι E J 0).2.2.1 hE) (fun p q => by
    rw [rowSchedule, blockDiagonal_apply]
    split_ifs
    exacts [hSide _ _, abs_zero.trans_le hAux]) hWProp hWSpec
  obtain ⟨e, Q, e0, hQ⟩ := exists_integral_matrix_multiple P
  have fix : ∀ x ∈ C, flattenedMulVecMap P x = x := fun x hx => ratMatrixToReal_injective (Matrix.ext fun i j =>
    congrFun ((flatten_real_matrix_action P x).trans (p2 _ ((hMinimal _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • flattenedMulVecMap P (queryKey z) = queryKey (flattenedMulVecMap Q z) := fun z => by rw [intMatrixToRat_matrix_action, ← hQ, smul_matrix_action]
  refine ⟨flattenedMulVecMap P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((hMinimal _).1 (flatten_real_matrix_action P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := hPSpec (flattenMatrix (realMatrix x)) (flattenMatrix (realMatrix y))
    rw [← flatten_real_matrix_action, ← flatten_real_matrix_action, block_pairing_eq_rat_trace thetaTensorPowerProperties_holds, block_pairing_eq_rat_trace thetaTensorPowerProperties_holds] at this
    exact_mod_cast this
  · convert hPProp (a, b) (i, j)
    simp [flattenedMulVecMap, flattenMatrix, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : rowSchedule J * realMatrix (queryKey Q) = realMatrix (queryKey Q) * rowSchedule J := by
      have : realMatrix (queryKey Q) = (e : ℝ) • realMatrix P := by
        rw [← hQ]
        ext p q
        simp [realMatrix]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show rowSchedule J * realMatrix P = _ from hPBound]
    have hOne : flattenedMulVecMap Q 1 = (e : ℤ) • 1 := intMatrixToRat_injective (by rw [← int, intMatrixToRat_zsmul, intMatrixToRat_one, fix 1 C.one_mem, Int.cast_natCast])
    have hDvd : ∀ i j, (e : ℤ) * N ∣ (flattenedMulVecMap Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * shiftedVertexProduct Q j l) i l := by
        rw [show (e : ℤ) • u = u * flattenedMulVecMap Q 1 by rw [hOne, Matrix.mul_smul, mul_one], mul_apply]
        simp only [matrix_action_eq_sum_blocks, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, matrix_action_eq_sum_blocks, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (shiftedVertexProduct Q j l) (commute_block_of_blockDiagonal c1 j l) i l)
    choose m hm using hDvd
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← intMatrixToRat_zsmul]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

end ThetaMatrixArithmetic
