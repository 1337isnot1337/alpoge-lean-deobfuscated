/- Reading edition
Establishes compatibility of Frobenius lifts and reductions with matrix operations,
derives local and global defect identities, and bounds reduction errors for images and
kernels.
-/

module

public import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.D.DeterminantValuationOfMatrixImages
import P.Auxiliary.L.LogarithmicPrimeFactorization

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SubmoduleModel SubmoduleModel.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem int_matrix_cast_one [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem int_matrix_cast_mul2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem intMatrixCast_selection (f : κ → ι) : intMatrixCast R (coordinateMatrix ℤ f) = coordinateMatrix R f := coordinateMatrix_map (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem intMatrixCast_selection_transpose (f : κ → ι) : intMatrixCast R (coordinateMatrix ℤ f).transpose = (coordinateMatrix R f).transpose := by
  rw [← intMatrixCast_selection R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem permMatrix_eq_selection_symm (e : ι ≃ κ) : equivMatrix R e = coordinateMatrix R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [equivMatrix, coordinateMatrix, h, e.eq_symm_apply]
end Cast
private theorem map_matrix_mul2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : commutant_bound_of_pow_sub (s * t) S = commutant_bound_of_pow_sub s (commutant_bound_of_pow_sub t S) := by
  rw [commutant_bound_of_pow_sub, int_matrix_cast_mul2, ← Sub.map_map2]
private theorem sigma_tensor_eq_inf_comap {K : Type} [Field K] {M : FiniteRankModel.{0} K} (U : ι → M.Sub Unit) :
    LocalModels.productSub U = Finset.univ.inf fun j => (U j).comap2 (coordinateMatrix K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem frobenius_lift_is_integral_saturated (S : A.M.Sub ι) : (A.pl ℓ).T.isIntegralSaturated (A.transferMap ℓ S) := (A.pure2 ℓ S).1
private theorem frobenius_lift_mem (S : A.M.Sub ι) : A.transferMap ℓ S ∈ (A.pl ℓ).T.C ι := (frobenius_lift_is_integral_saturated ℓ S).1
private theorem frobenius_lift_le_pow (S : A.M.Sub ι) : A.transferMap ℓ S ≤ (A.pl ℓ).T.o.pow ι := (frobenius_lift_is_integral_saturated ℓ S).2.1
theorem lift_top2 : A.transferMap ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  SubmoduleGrowthTheory.eq_of_le_of_growth_rate_eq (frobenius_lift_is_integral_saturated ℓ ⊤) SubmoduleGrowthTheory.saturated_origin_pow_growth_rate (frobenius_lift_le_pow ℓ ⊤) (by
    rw [(A.pure2 ℓ ⊤).2, SubmoduleGrowthTheory.growth_rate_base_pow, FiniteRankModel.dim_top, A.mass, mul_one])
theorem lift_bot : A.transferMap ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (SubmoduleGrowthTheory.eq_of_le_of_growth_rate_eq SubmoduleGrowthTheory.saturated_bot_growth_rate (frobenius_lift_is_integral_saturated ℓ ⊥) bot_le (by rw [(A.pure2 ℓ ⊥).2, SubmoduleGrowthTheory.val_bot3, FiniteRankModel.dim_bot])).symm
theorem lift_inf2 (S S' : A.M.Sub ι) : A.transferMap ℓ (S ⊓ S') = A.transferMap ℓ S ⊓ A.transferMap ℓ S' := by
  classical
  simpa only [int_matrix_cast_one, comap_one] using A.frobeniusLift_comap ℓ 1 S S'
theorem lift_kernel (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.transferMap ℓ (nsmul_eq_zero_of_mem_kernel t S) = A.transferMap ℓ S ⊓ SubmoduleModel.Sub.comap2 t ⊥ := by
  rw [A.frobeniusLift_comap, lift_bot]
private theorem lift_finset_inf_comap {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.transferMap ℓ (s.inf fun j => (S j).comap2 (intMatrixCast ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.transferMap ℓ (S j)).comap2 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lift_top2 ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.frobeniusLift_comap, ih, inf_assoc, inf_comm (s.inf _)]
theorem lift_stack {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.transferMap ℓ (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = SubmoduleModel.Sub.stack fun j => A.transferMap ℓ (S j) := by
  have h := lift_finset_inf_comap ℓ Finset.univ (fun j => coordinateMatrix ℤ fun i : ι => (i, j)) S
  simp only [intMatrixCast_selection, ← stack_eq_inf_comap] at h
  rw [h, inf_eq_right]
  exact fun x hx => mem_step_iff_fixed.2 fun p => mem_step_iff_fixed.1 (frobenius_lift_le_pow ℓ (S p.2) (mem_pi2.1 hx p.2)) p.1
open Classical in
theorem lift_sigmaTensor (U : ι → A.M.Sub Unit) : A.transferMap ℓ (LocalModels.productSub U) =
    Finset.univ.inf fun j => (A.transferMap ℓ (U j)).comap2 fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := lift_finset_inf_comap ℓ Finset.univ (fun j : ι => coordinateMatrix ℤ fun _ : Unit => j) U
  simp only [intMatrixCast_selection] at h
  rw [sigma_tensor_eq_inf_comap, h]
  refine inf_eq_right.2 fun x hx => mem_step_iff_fixed.2 fun j => ?_
  have := frobenius_lift_le_pow ℓ (U j) (mem_comap_coordinateMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j)))
  rwa [pow_unit] at this
theorem lift_map_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.transferMap ℓ (commutant_bound_of_pow_sub t S) = (A.transferMap ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.map_frobenius_lift2 ℓ t S)
  have h' : intMatrixCast ℚ s * intMatrixCast ℚ t = 1 := by rw [← int_matrix_cast_mul2, h, int_matrix_cast_one]
  have e : (1 - intMatrixCast ℚ t * intMatrixCast ℚ s) = intMatrixCast ℚ (1 - t * s) := by
    rw [← int_matrix_cast_mul2, ← int_matrix_cast_one ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [commutant_bound_of_pow_sub, map_eq_inf_comap_of_leftInverse h', map_eq_inf_comap_of_leftInverse h, A.frobeniusLift_comap, e, ← top_inf_eq (Sub.comap2 _ ⊥), lift_kernel]
  exact inf_le_inf_right _ inf_le_right
theorem rel_map_lift_shift (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.transferMap ℓ S).map t) ((A.pl ℓ).T.scale2 ϑ ((A.transferMap ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteRankModel.size2 (commutant_bound_of_pow_sub t S)) := by
  have e := SubmoduleGrowthTheory.rel_map_shift_add_kernel_growth t (frobenius_lift_is_integral_saturated ℓ S) (lift_kernel ℓ t S ▸ frobenius_lift_is_integral_saturated ℓ (nsmul_eq_zero_of_mem_kernel t S)) h
  rw [← lift_kernel, (A.pure2 ℓ S).2, (A.pure2 ℓ _).2, FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteRankModel.dim_nonneg _)) (mul_nonneg h (FiniteRankModel.dim_nonneg _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem extendedLocalDefect_mul_of_surjective [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : commutant_bound_of_pow_sub t S = ⊤) :
    A.localMapDefect ℓ (p * t) S = A.localMapDefect ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (intMatrixCast ℚ p).det := by
    rw [intMatrixCast, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : commutant_bound_of_pow_sub (p * t) S = ⊤ := by
    rw [map_matrix_mul2, hS]
    exact Sub.map_top_of_rightInverse (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.transferMap ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.map_frobenius_lift2 ℓ t S).trans (frobenius_lift_le_pow ℓ _)
  unfold commutant_bound_of_pow_sub at hS hS'
  rw [localMapDefect, localMapDefect, hS, hS', lift_top2, ← Sub.map_map2,
    SubmoduleGrowthTheory.rel_base_map_eq_add_of_det_ne_zero A ℓ hp ((A.pl ℓ).T.mapMem t _ (frobenius_lift_mem ℓ S)) hle, SubmoduleGrowthTheory.rel_base_map_eq_padicValInt_det A ℓ hp, add_comm]

theorem extendedLocalDefect_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localMapDefect ℓ t S = 0 :=
  (A.pl ℓ).T.rel_eq_zero_of_le (lift_map_of_left_inverse ℓ h S).le
theorem extendedLocalDefect_mul_add_rel (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefect ℓ (s * t) S + (A.pl ℓ).T.rel (A.transferMap ℓ (nsmul_eq_zero_of_mem_kernel s (commutant_bound_of_pow_sub t S))) ((A.transferMap ℓ (nsmul_eq_zero_of_mem_kernel (s * t) S)).map t) =
      A.localMapDefect ℓ s (commutant_bound_of_pow_sub t S) + A.localMapDefect ℓ t S := by
  have hXY : (A.transferMap ℓ S).map t ≤ A.transferMap ℓ (commutant_bound_of_pow_sub t S) := A.map_frobenius_lift2 ℓ t S
  have hK : A.transferMap ℓ (commutant_bound_of_pow_sub t S) ⊓ Sub.comap2 s ⊥ ⊓ (A.transferMap ℓ S).map t = (A.transferMap ℓ S ⊓ Sub.comap2 (s * t) ⊥).map t := by
    rw [← Sub.comap_comap2, map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.localMapDefect ℓ (s * t) S = A.localMapDefect ℓ s (commutant_bound_of_pow_sub t S) +
      (A.pl ℓ).T.rel ((A.transferMap ℓ (commutant_bound_of_pow_sub t S)).map s) (((A.transferMap ℓ S).map t).map s) := by
    rw [localMapDefect, int_matrix_cast_mul2, ← Sub.map_map2, ← Sub.map_map2]
    exact (A.pl ℓ).T.rel_add (Sub.map_mono2 s hXY) (A.map_frobenius_lift2 ℓ s (commutant_bound_of_pow_sub t S))
  have h₂ := (A.pl ℓ).T.rel_eq_rel_map_add_rel_kernel s hXY
  rw [← (A.pl ℓ).T.rel_refl (_ ⊓ _), hK] at h₂
  rw [h₁, lift_kernel, lift_kernel, add_assoc, ← h₂]
  rfl
theorem extendedLocalDefect_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefect ℓ (s * t) S ≤ A.localMapDefect ℓ s (commutant_bound_of_pow_sub t S) + A.localMapDefect ℓ t S :=
  le_self_add.trans (extendedLocalDefect_mul_add_rel ℓ s t S).le
theorem extendedLocalDefect_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefect ℓ (q • t) S = A.localMapDefect ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteRankModel.size2 (commutant_bound_of_pow_sub t S)) := by
  classical
  have e : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.mapMem t _ (frobenius_lift_mem ℓ S)
  have e' : (A.transferMap ℓ S).map (q • t) = (A.pl ℓ).T.scale2 (padicValInt ℓ q) ((A.transferMap ℓ S).map t) := by
    rw [← A.shiftOverlap ℓ _ hC q hq, Sub.map_map2, Matrix.smul_mul, Matrix.one_mul]
  rw [localMapDefect, e, map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (map_smul_matrix_le q t _) (A.map_frobenius_lift2 ℓ t S), e', rel_map_lift_shift ℓ t S (Nat.cast_nonneg _), localMapDefect]
theorem extendedLocalDefect_blockDiagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.localMapDefect ℓ (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = A.localMapDefect ℓ t S + A.localMapDefect ℓ t' S' := by
  have e : intMatrixCast ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
    simp [intMatrixCast, Matrix.fromBlocks_map]
  rw [localMapDefect, e, map_blockSum_fromBlocks, A.blockSum3, A.blockSum3, map_blockSum_fromBlocks, MeasuredSystem.rel_blockSum, localMapDefect, localMapDefect]
theorem extendedLocalDefect_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.localMapDefect ℓ (t.submatrix f.symm e.symm) (perm_matrix e S) = A.localMapDefect ℓ t S := by
  classical
  have he : coordinateMatrix ℤ e * coordinateMatrix ℤ e.symm = 1 := by ext; simp [coordinateMatrix_mul, coordinateMatrix, Matrix.one_apply, eq_comm]
  have hf : coordinateMatrix ℤ f * coordinateMatrix ℤ f.symm = 1 := by ext; simp [coordinateMatrix_mul, coordinateMatrix, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * coordinateMatrix ℤ e.symm = coordinateMatrix ℤ f.symm * t := by
    rw [coordinateMatrix_mul f.symm]
    ext; simp [coordinateMatrix, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : commutant_bound_of_pow_sub (t.submatrix f.symm e.symm) (commutant_bound_of_pow_sub (coordinateMatrix ℤ e.symm) S) = commutant_bound_of_pow_sub (coordinateMatrix ℤ f.symm) (commutant_bound_of_pow_sub t S) := by
    rw [← map_matrix_mul2, hc, map_matrix_mul2]
  have h₂ := lift_map_of_left_inverse ℓ he S
  have h₃ := lift_map_of_left_inverse ℓ hf (commutant_bound_of_pow_sub t S)
  unfold commutant_bound_of_pow_sub at h₁ h₂ h₃
  rw [localMapDefect, perm_matrix, permMatrix_eq_selection_symm, ← intMatrixCast_selection, h₁, h₂, h₃, Sub.map_map2, hc, ← Sub.map_map2, MeasuredSystem.rel_map_map_of_left_inverse _ hf,
    localMapDefect]
theorem extendedLocalDefect_renaming (g : finiteRenamingGroup CoordSlot) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefect ℓ t ((A.act.hom g).app ι S) = A.localMapDefect ℓ t S := by
  rw [localMapDefect, ← (A.act.hom g).mapComm, ← A.actionCompat, ← A.actionCompat, ← (A.localAction ℓ).map g t _ (frobenius_lift_mem ℓ S),
    (A.localAction ℓ).rel g _ (frobenius_lift_mem ℓ _) _ ((A.pl ℓ).T.mapMem t _ (frobenius_lift_mem ℓ S)), localMapDefect]
theorem joinDefect_eq_localDefect [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localJoinDefect ℓ S S' = A.localDefect ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 S S') := by
  have e : intMatrixCast ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [intMatrixCast, Matrix.fromCols_map, ← intMatrixCast, int_matrix_cast_one]
  rw [localDefect, e, map_blockSum_fromCols, A.blockSum3, map_blockSum_fromCols, localJoinDefect]
  simp only [Sub.map_one2]
theorem localDefect_eq_toReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localDefect ℓ t S = (A.localMapDefect ℓ t S).toReal := rfl
theorem extendedLocalDefect_ne_top {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalMapDefect t S ≠ ∞) : A.localMapDefect ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem toReal_log_mul_extendedLocalDefect (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.localMapDefect ℓ t S).toReal = Real.log ℓ * A.localDefect ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localDefect_eq_toReal]
theorem tau_eq_toReal_extendedTau {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalMapDefect t S ≠ ∞) : A.tau2 t S = (A.globalMapDefect t S).toReal := by
  rw [globalMapDefect, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), tau2]
  simp only [toReal_log_mul_extendedLocalDefect]
theorem summable_log_mul_localDefect {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalMapDefect t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localDefect ℓ t S := by
  simpa only [toReal_log_mul_extendedLocalDefect] using ENNReal.summable_toReal h
theorem extendedTau_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalMapDefect (q • t) S = A.globalMapDefect t S + ENNReal.ofReal (FiniteRankModel.size2 (commutant_bound_of_pow_sub t S) * Real.log |(q : ℝ)|) := by
  have hsum := (hasSum_log_mul_padicValInt q).mul_left (FiniteRankModel.size2 (commutant_bound_of_pow_sub t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ FiniteRankModel.size2 (commutant_bound_of_pow_sub t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (FiniteRankModel.dim_nonneg _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, globalMapDefect, globalMapDefect, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [extendedLocalDefect_smul ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem red_top : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  FiniteRankModel.eq_of_le_of_dim_le le_top (by rw [A.dim_red, FiniteRankModel.dim_top, FiniteRankModel.dim_top, A.mass, (A.res P).mass])
theorem red_bot : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (FiniteRankModel.eq_of_le_of_dim_le bot_le (by rw [A.dim_red, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot])).symm
private theorem map_red_le_of_map_le {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (intMatrixCast ℚ t) ≤ S') :
    (A.red P S).map (intMatrixCast _ t) ≤ A.red P S' := (A.red_shift_bounds P t S).1.trans ((A.red P).monotone h)
theorem red_sigmaTensor (U : ι → A.M.Sub Unit) : A.red P (LocalModels.productSub U) = LocalModels.productSub fun j => A.red P (U j) := by
  classical
  rw [sigma_tensor_eq_inf_comap, sigma_tensor_eq_inf_comap]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_comap_le_of_sum_eq_one _ _ (sum_coordinate_projection_eq_one _ ι) fun j => ?_)
  · rw [← intMatrixCast_selection]
    exact map_le_iff_le_comap3.1 (map_red_le_of_map_le P (map_le_iff_le_comap3.2 (intMatrixCast_selection ℚ _ ▸ Finset.inf_le hj)))
  · rw [← intMatrixCast_selection_transpose]
    exact map_red_le_of_map_le P (intMatrixCast_selection_transpose ℚ _ ▸ map_coordinate_le_inf_comap U j)
theorem red_stack {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = SubmoduleModel.Sub.stack fun j => A.red P (S j) := by
  classical
  rw [stack_eq_inf_comap fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_comap_le_of_sum_eq_one _ _ (sum_block_projection_eq_one _ ι J) fun j => ?_)
  · rw [← intMatrixCast_selection, stack_eq_inf_comap]
    exact map_le_iff_le_comap3.1 (map_red_le_of_map_le P (map_le_iff_le_comap3.2 (intMatrixCast_selection ℚ _ ▸ Finset.inf_le hj)))
  · rw [← intMatrixCast_selection_transpose]
    exact map_red_le_of_map_le P (intMatrixCast_selection_transpose ℚ _ ▸ map_coordinate_le_stack S j)
theorem red_inf_comap_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.comap2 (intMatrixCast ℚ t)) ≤ A.red P S ⊓ (A.red P S').comap2 (intMatrixCast _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (map_le_iff_le_comap3.1 (map_red_le_of_map_le P (map_le_iff_le_comap3.2 inf_le_right)))
theorem red_image_kernel_dist_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.localMapDefect P t S ≠ ∞) :
    ValuedLattice.dist2 (A.red P (commutant_bound_of_pow_sub t S)) (X.map (intMatrixCast _ t) : (A.res P).M.Sub κ) +
      ValuedLattice.dist2 (A.red P (nsmul_eq_zero_of_mem_kernel t S)) (X ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast _ t) ⊥) ≤
    ValuedLattice.dist2 (A.red P S) X + 2 * A.localDefect P t S := by
  obtain ⟨hle, hrel⟩ := A.red_shift_bounds P t S
  have hRedLeInf : A.red P (nsmul_eq_zero_of_mem_kernel t S) ≤ A.red P S ⊓ Sub.comap2 (intMatrixCast _ t) ⊥ := red_bot (ι := κ) P ▸ red_inf_comap_le P t S ⊥
  have h₁ : ValuedLattice.dist2 (A.red P (commutant_bound_of_pow_sub t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ) ≤ A.localDefect P t S := by
    rw [FiniteRankModel.valDist_of_le hle, ← FiniteRankModel.rel_toReal_eq_dim_sub hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : ValuedLattice.dist2 (A.red P (nsmul_eq_zero_of_mem_kernel t S)) (A.red P S ⊓ Sub.comap2 (intMatrixCast _ t) ⊥) =
      ValuedLattice.dist2 (A.red P (commutant_bound_of_pow_sub t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ) := by
    have e := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S
    have e' := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast _ t) (A.red P S)
    rw [ValuedLattice.valDist_comm, FiniteRankModel.valDist_of_le hRedLeInf, FiniteRankModel.valDist_of_le hle, A.dim_red, A.dim_red]
    rw [A.dim_red] at e'
    linarith
  have h₃ := FiniteRankModel.dist_map_add_dist_kernel_le (intMatrixCast _ t) (A.red P S) X
  have h₄ := ValuedLattice.valDist_triangle (A.red P (commutant_bound_of_pow_sub t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ)
    (X.map (intMatrixCast _ t))
  have h₅ := ValuedLattice.valDist_triangle (A.red P (nsmul_eq_zero_of_mem_kernel t S)) (A.red P S ⊓ Sub.comap2 (intMatrixCast _ t) ⊥)
    (X ⊓ Sub.comap2 (intMatrixCast _ t) ⊥)
  linarith

end ArithmeticModel
end AuxiliaryTheory
