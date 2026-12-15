/- Reading edition
Sums local contributions with logarithmic prime weights to derive scaling, determinant,
composition, block decomposition and invariance formulas for integer matrix volumes.
-/

module

public import P.Auxiliary.R.RationalMatrixKernelsAndDegrees
import P.Auxiliary.L.LogarithmicPrimeFactorization

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace AuxiliaryTheory
namespace MatrixAndDegreeTheory
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : ArithmeticModel} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem localTau_eq_of_agree_on (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ comap2 (intMatrixCast ℚ t - intMatrixCast ℚ t') ⊥) :
    A.localMapDefect ℓ t S = A.localMapDefect ℓ t' S := by
  have hFrobeniusLiftLe : A.transferMap ℓ S ≤ comap2 (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← intMatrixCast_sub, lift_kernel]
    exact inf_le_right
  rw [localMapDefect, localMapDefect, map_eq_of_le_ker_sub h, map_eq_of_le_ker_sub hFrobeniusLiftLe]

theorem localTau_eq_fromCols_add_kernel [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : commutant_bound_of_pow_sub t' S' ≤ commutant_bound_of_pow_sub t S) :
    A.localMapDefect ℓ t S = A.localMapDefect ℓ (fromCols t t') (blockSum2 S S') +
      A.localMapDefect ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (nsmul_eq_zero_of_mem_kernel (fromCols t t') (blockSum2 S S')) := by
  have hle : (A.transferMap ℓ S).map t ⊔ (A.transferMap ℓ S').map t' ≤ A.transferMap ℓ (commutant_bound_of_pow_sub t S) :=
    sup_le (A.map_frobenius_lift2 ℓ t S) ((A.map_frobenius_lift2 ℓ t' S').trans ((A.transferMap ℓ).monotone h))
  have hEq18 := map_snd_inf_ker_fromCols S S' (intMatrixCast ℚ t) (intMatrixCast ℚ t')
  rw [inf_eq_left.2 (map_le_iff_le_comap3.1 h)] at hEq18
  rw [localMapDefect, localMapDefect, localMapDefect, lift_kernel, A.blockSum3, map_snd_inf_ker_fromCols, nsmul_eq_zero_of_mem_kernel, intMatrixCast_fromCols, intMatrixCast_fromCols, intMatrixCast_zero,
    intMatrixCast_one, hEq18, (A.pl ℓ).T.rel_refl, ← MeasuredSystem.rel_map_eq_rel_comap, map_blockSum_fromCols, map_blockSum_fromCols, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, MeasuredSystem.rel_sup_left_comm]

theorem tau_eq_of_localTau_eq {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.localMapDefect ℓ t S = A.localMapDefect ℓ t' S') :
    A.tau2 t S = A.tau2 t' S' := by simp only [tau2, localDefect_eq_toReal, h]

theorem tau_zero_of_localTau_zero {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.localMapDefect ℓ t S = 0) : A.tau2 t S = 0 := by
  simp [tau2, localDefect_eq_toReal, h]

theorem tau_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.tau2 t S = 0 :=
  tau_zero_of_localTau_zero fun ℓ => extendedLocalDefect_of_left_inverse ℓ h S

def logSum2 (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem primeLogSum_add (f g : Nat.Primes → ℝ≥0∞) : logSum2 (fun ℓ => f ℓ + g ℓ) = logSum2 f + logSum2 g := by
  simp only [logSum2, mul_add, ENNReal.tsum_add]

theorem tauENNReal_eq_primeLogSum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.globalMapDefect t S = logSum2 fun ℓ => A.localMapDefect ℓ t S := rfl

theorem primeLogSum_padicValInt (q : ℤ) : logSum2 (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := hasSum_log_mul_padicValInt q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_abs_intCast_nonneg (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : DegreeTheory A)
include d

theorem tau_add_eq_primeLogSum_toReal (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.tau2 t S + A.tau2 t' S' = (logSum2 fun ℓ => A.localMapDefect ℓ t S + A.localMapDefect ℓ t' S').toReal := by
  rw [primeLogSum_add, tau_eq_toReal_extendedTau (d.summable t S hS), tau_eq_toReal_extendedTau (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), tauENNReal_eq_primeLogSum, tauENNReal_eq_primeLogSum]

theorem tau_eq_add_of_localTau_eq_add {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.Generated X) (hS : A.Generated S) (hS' : A.Generated S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.localMapDefect ℓ u X = A.localMapDefect ℓ t S + A.localMapDefect ℓ t' S') : A.tau2 u X = A.tau2 t S + A.tau2 t' S' := by
  rw [tau_add_eq_primeLogSum_toReal d hS hS', tau_eq_toReal_extendedTau (d.summable u X hX), tauENNReal_eq_primeLogSum, funext h]

theorem tau_smul (hS : A.Generated S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.tau2 (q • t) S = A.tau2 t S + FiniteRankModel.size2 (commutant_bound_of_pow_sub t S) * Real.log |(q : ℝ)| := by
  rw [tau_eq_toReal_extendedTau (d.summable _ S hS), tau_eq_toReal_extendedTau (d.summable t S hS), extendedTau_smul hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (FiniteRankModel.dim_nonneg _) (log_abs_intCast_nonneg q))]

theorem tau_mul_of_image_top [DecidableEq κ] (hS : A.Generated S) {t : Matrix κ ι ℤ} (ht : commutant_bound_of_pow_sub t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.tau2 (p * t) S = A.tau2 t S + Real.log |(p.det : ℝ)| := by
  rw [tau_eq_toReal_extendedTau (d.summable _ S hS), tau_eq_toReal_extendedTau (d.summable t S hS), tauENNReal_eq_primeLogSum, funext fun ℓ => extendedLocalDefect_mul_of_surjective ℓ hp ht,
    primeLogSum_add, primeLogSum_padicValInt, ← tauENNReal_eq_primeLogSum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_abs_intCast_nonneg _)]

theorem tau_mul_add_tau_kernel (hS : A.Generated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.tau2 (s * t) S + A.tau2 t (nsmul_eq_zero_of_mem_kernel (s * t) S) = A.tau2 s (commutant_bound_of_pow_sub t S) + A.tau2 t S := by
  rw [tau_add_eq_primeLogSum_toReal d hS (generated_inf_ker _ hS), tau_add_eq_primeLogSum_toReal d (generated_map _ hS) hS]
  refine congrArg (fun f => (logSum2 f).toReal) (funext fun ℓ => ?_)
  rw [← extendedLocalDefect_mul_add_rel, ← image_kernel_mul]
  rfl

theorem height_smul_origin_fixed (hS : A.Generated S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.volume3 S (q • t) = d.volume3 S t + FiniteRankModel.size2 (commutant_bound_of_pow_sub t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [DegreeTheory.volume3, DegreeTheory.volume3, tau_smul d hS hq, int_image_eq_map_of_smul hq' (intMatrixCast_smul q t), int_kernel_eq_inf_ker_of_smul hq' (intMatrixCast_smul q t), add_assoc]

theorem volume_eval_scale {t t' : Matrix κ ι ℤ} (h : S ≤ comap2 (intMatrixCast ℚ t - intMatrixCast ℚ t') ⊥) : d.volume3 S t = d.volume3 S t' := by
  rw [DegreeTheory.volume3, DegreeTheory.volume3, tau_eq_of_localTau_eq fun ℓ => localTau_eq_of_agree_on ℓ h, nsmul_eq_zero_of_mem_kernel, inf_ker_eq_of_le_ker_sub h, commutant_bound_of_pow_sub, map_eq_of_le_ker_sub h]

theorem volume_zero_of_image_bot {t : Matrix κ ι ℤ} (h : commutant_bound_of_pow_sub t S = ⊥) : d.volume3 S t = 0 := by
  have hKernelEq : nsmul_eq_zero_of_mem_kernel t S = S := inf_eq_left.2 (map_le_iff_le_comap3.1 h.le)
  have hZero12 : A.tau2 t S = 0 := tau_zero_of_localTau_zero fun ℓ => (A.pl ℓ).T.rel_eq_zero_of_le (by
    rw [show S.map (intMatrixCast ℚ t) = ⊥ from h, lift_bot]
    exact bot_le)
  rw [DegreeTheory.volume3, hKernelEq, h, hZero12, deg_bot]
  ring

theorem volume_eq_add_of_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.volume3 S t = d.deg S - d.deg (commutant_bound_of_pow_sub t S) := by
  have h' : intMatrixCast ℚ s * intMatrixCast ℚ t = 1 := by rw [← intMatrixCast_mul, h, intMatrixCast_one]
  rw [DegreeTheory.volume3, tau_zero_of_left_inverse h, nsmul_eq_zero_of_mem_kernel, comap_bot_of_leftInverse h', inf_bot_eq, deg_bot, sub_zero, add_zero]

theorem volume_block_diagonal (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.volume3 (blockSum2 S S') (fromBlocks t 0 0 t') = d.volume3 S t + d.volume3 S' t' := by
  rw [DegreeTheory.volume3, tau_eq_add_of_localTau_eq_add d (generated_direct_sum hS hS') hS hS' fun ℓ => extendedLocalDefect_blockDiagonal ℓ t t' S S', nsmul_eq_zero_of_mem_kernel, commutant_bound_of_pow_sub,
    intMatrixCast_block_diag, blockSum_inf_ker_block_diag, map_blockSum_fromBlocks, d.blockSum _ _ hS hS', d.blockSum _ _ (generated_inf_ker t hS) (generated_inf_ker t' hS'),
    d.blockSum _ _ (generated_map _ hS) (generated_map _ hS'), DegreeTheory.volume3, DegreeTheory.volume3]
  ring

theorem volume_reindex (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.Generated S) (t : Matrix κ ι ℤ) :
    d.volume3 (perm_matrix e S) (t.submatrix f.symm e.symm) = d.volume3 S t := by
  have cast : intMatrixCast ℚ (t.submatrix f.symm e.symm) = (intMatrixCast ℚ t).submatrix f.symm e.symm := rfl
  rw [DegreeTheory.volume3, tau_eq_of_localTau_eq fun ℓ => extendedLocalDefect_reindex ℓ e f t S, nsmul_eq_zero_of_mem_kernel, commutant_bound_of_pow_sub, cast, inf_ker_reindex_submatrix, map_reindex_submatrix, d.reindex e _ hS,
    d.reindex e _ (generated_inf_ker t hS), d.reindex f _ (generated_map _ hS), DegreeTheory.volume3]

theorem volume_renaming_invariant (g : finiteRenamingGroup CoordSlot) (hS : A.Generated S) (t : Matrix κ ι ℤ) :
    d.volume3 ((A.act.hom g).app ι S) t = d.volume3 S t := by
  have hKernelEq : nsmul_eq_zero_of_mem_kernel t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (nsmul_eq_zero_of_mem_kernel t S) := by
    rw [SubmoduleModel.Hom.app_inf, (A.act.hom g).comapComm, SubmoduleModel.Hom.app_bot]
  rw [DegreeTheory.volume3, tau_eq_of_localTau_eq fun ℓ => extendedLocalDefect_renaming ℓ g t S, hKernelEq, commutant_bound_of_pow_sub, ← (A.act.hom g).mapComm, d.act g _ hS,
    d.act g _ (generated_inf_ker t hS), d.act g _ (generated_map _ hS), DegreeTheory.volume3]

theorem volume_mul_of_image_top [DecidableEq κ] (hS : A.Generated S) {t : Matrix κ ι ℤ} (ht : commutant_bound_of_pow_sub t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.volume3 S (p * t) = d.volume3 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (intMatrixCast ℚ p).det := by
    rw [intMatrixCast, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hExtensionRelation : commutant_bound_of_pow_sub (p * t) S = commutant_bound_of_pow_sub t S := by
    rw [int_image_mul, ht]
    exact SubmoduleModel.Sub.map_top_of_rightInverse (Matrix.mul_nonsing_inv _ hu)
  have hKernelEq : nsmul_eq_zero_of_mem_kernel (p * t) S = nsmul_eq_zero_of_mem_kernel t S := by
    rw [nsmul_eq_zero_of_mem_kernel, intMatrixCast_mul, ← comap_comap2, comap_bot_of_leftInverse (Matrix.nonsing_inv_mul _ hu)]
  rw [DegreeTheory.volume3, hExtensionRelation, hKernelEq, tau_mul_of_image_top d hS ht hp, DegreeTheory.volume3, add_assoc]

theorem volume_mul_add_volume_kernel (hS : A.Generated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.volume3 S (s * t) + d.volume3 (nsmul_eq_zero_of_mem_kernel (s * t) S) t = d.volume3 S t + d.volume3 (commutant_bound_of_pow_sub t S) s := by
  have := tau_mul_add_tau_kernel d hS s t
  simp only [DegreeTheory.volume3, kernel_kernel_mul, image_kernel_mul, int_image_mul]
  linarith

theorem volume_fromCols_eq_sub_kernel [DecidableEq ι'] (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : commutant_bound_of_pow_sub t' S' ≤ commutant_bound_of_pow_sub t S) :
    d.volume3 (blockSum2 S S') (fromCols t t') = d.volume3 S t -
      d.volume3 (nsmul_eq_zero_of_mem_kernel (fromCols t t') (blockSum2 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := generated_direct_sum hS hS'
  have hZero12 := tau_eq_add_of_localTau_eq_add d hS hX (generated_inf_ker _ hX) fun ℓ => localTau_eq_fromCols_add_kernel ℓ h
  have hExtensionRelation : commutant_bound_of_pow_sub (fromCols t t') (blockSum2 S S') = commutant_bound_of_pow_sub t S := by
    rw [commutant_bound_of_pow_sub, intMatrixCast_fromCols, map_blockSum_fromCols, sup_eq_left.2 h]
  have hEq18 : commutant_bound_of_pow_sub (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (nsmul_eq_zero_of_mem_kernel (fromCols t t') (blockSum2 S S')) = S' := by
    rw [commutant_bound_of_pow_sub, nsmul_eq_zero_of_mem_kernel, intMatrixCast_fromCols, intMatrixCast_fromCols, intMatrixCast_zero, intMatrixCast_one, map_snd_inf_ker_fromCols]
    exact inf_eq_left.2 (map_le_iff_le_comap3.1 h)
  have hKernelEq : nsmul_eq_zero_of_mem_kernel (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (nsmul_eq_zero_of_mem_kernel (fromCols t t') (blockSum2 S S')) =
      blockSum2 (nsmul_eq_zero_of_mem_kernel t S) ⊥ := by
    rw [nsmul_eq_zero_of_mem_kernel, nsmul_eq_zero_of_mem_kernel, intMatrixCast_fromCols, intMatrixCast_fromCols, intMatrixCast_zero, intMatrixCast_one, inf_ker_fromCols_inf_ker_snd]
  simp only [DegreeTheory.volume3, hExtensionRelation, hEq18, hKernelEq]
  rw [d.blockSum _ _ hS hS', d.blockSum _ _ (generated_inf_ker t hS) generated_bot, deg_bot]
  linarith

end MatrixAndDegreeTheory
end AuxiliaryTheory
