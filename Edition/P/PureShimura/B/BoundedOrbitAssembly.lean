/- Reading edition
Combines the rational approximation input, discriminant finiteness, Galois compatibility
and denominator bounds to show that integrality-preserving ℓ-adic conjugations move
lattice vectors by a bounded amount.
-/

import P.PureShimura.P.PadicLevelBoundsAndTaggedLimits

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity
open Matrix PureShimura2.L PureShimura2.LinearGroup

theorem pow_bound_le_counting_bound : reductionChain := fun ap cl S hCardS la D ℓ _ y m s c => by
  classical
  obtain ⟨g1, g2, -⟩ := hCardS D ℓ y m
  obtain ⟨s', f⟩ := g2 _ (integerLogHeight (ℓ := ℓ) c)
  obtain ⟨𝒟, d1, d2⟩ := cl D.n (killingMatrix2 D.L ℤ).det
  choose! N n0 n1 using la D y m (s ∪ s')
  obtain ⟨B, hB⟩ := (d1.image fun p => ‖((N p.1 p.2 : ℚ_[ℓ]))⁻¹‖).bddAbove
  refine ⟨B, fun g a t x w => ?_⟩
  obtain ⟨L', J, j, e, A, A', α, i, k, a1, a2, a3, hAdjoint⟩ := ap ℓ D g a
  obtain ⟨q, hQSpec, j', κ, i'⟩ := d2 L' J j k
  have u := (isUnit_iff_isUnit_det _).1 a.1
  have hIntegral := isUnit_det_of_rank_eq i.1
  obtain ⟨b, r⟩ := n1 _ _ j' (ℓ ^ e) (κ.1 * A) (A' * κ⁻¹.1) (castMap2 κ * α) (integerLogHeight e) ⟨(rank_mul_eq_left_of_isUnit_det _ _ hIntegral).trans i'.1, rfl,
    fun z => by rw [mul_assoc, i.2.2.1, ← mul_assoc, i'.2.2.1, mulVec_mulVec, mul_assoc], fun z o => (congrArg (· ∈ _)
      ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ z) (ratMatrixToReal_mul _ _).symm))).mp (i'.2.2.2 _ (i.2.2.2 z o))⟩
    ((intCastMatrix_mul4 _ _).trans ((congrArg _ a1).trans (by rw [mul_smul_comm, Nat.cast_pow]; rfl)))
    ((intCastMatrix_mul4 _ _).trans ((congrArg (· * _) a2).trans (by
      rw [smul_mul_assoc, Nat.cast_pow, Matrix.mul_inv_rev, inv_eq_right_inv (A := castMap2 κ) (cast_integral_matrix_inv_products κ).1]))) (fun σ o => by
    obtain ⟨v, v1, v2⟩ := f σ fun z w => o z (Finset.mem_union_right _ w)
    obtain ⟨h, h1, -⟩ := (g1 σ v v1).1
    refine ⟨v, v1, ?_⟩
    rw [← pow_mul, mul_assoc κ.1, mul_assoc κ.1, ← mul_assoc _ A', ← mul_zero κ.1, ← zero_mul κ⁻¹.1]
    refine sameValueAt_mul2 congr_refl2 (sameValueAt_mul2 (sameValueAt_pow_iff_normBound.2 ?_) congr_refl2)
    have := ((((a3.smul e).mul (t h ⟨σ, v, fun z w => o z (Finset.mem_union_left _ w), v1, h1⟩ (taggedLimit_sub_one_bound h1 v2))).mul (hAdjoint.smul e)).mono
      (b := (e * 2 : ℕ)) (by omega)).add ((((intMatrix_level_zero A).mul (taggedLimit_approx h1 (e * 2))).mul (intMatrix_level_zero A')).mono (by omega)).neg2
    refine (congrArg (EntrywiseNormBound2 ℓ _) ?_).mp this
    rw [← smul_mul_assoc, ← mul_smul_comm]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    rw [show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map Rat.cast = intMatrixCastLinearMap ℓ A from (padicCast_eq_zpow_smul a1).symm,
      show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α⁻¹.map Rat.cast = intMatrixCastLinearMap ℓ A' from (padicCast_eq_zpow_smul a2).symm]
    noncomm_ring) x w
  have hNCastNeZero : (N q.1 q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n0 _ _ j').ne'
  have z : matrixCentralizer x = (N q.1 q.2 : ℚ)⁻¹ • α⁻¹ *ᵥ matrixCentralizer (κ⁻¹.1 *ᵥ b) := by
    rw [int_cast_mulVec_rat, ← r, mulVec_smul, mulVec_smul, inv_smul_smul₀ hNCastNeZero, mulVec_mulVec, mulVec_mulVec, mul_assoc, ← mul_assoc (queryKey _),
      show queryKey κ⁻¹.1 * castMap2 κ = 1 from (cast_integral_matrix_inv_products κ).2, one_mul, nonsing_inv_mul _ hIntegral, one_mulVec]
  rw [show (fun i => (x i : ℚ_[ℓ])) = (N q.1 q.2 : ℚ_[ℓ])⁻¹ • α⁻¹.map Rat.cast *ᵥ fun i => (((κ⁻¹.1 *ᵥ b) i : ℤ) : ℚ_[ℓ]) from
    funext fun i => by
      generalize κ⁻¹.1 *ᵥ b = b' at z
      simpa [matrixCentralizer, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun z i), mulVec_smul, mulVec_mulVec, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((hAdjoint.mul_vec_eq_of_cm_fixed_torsion _).trans (by
    simpa using (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => Padic.norm_int_le_one _))).trans (hB ⟨q, hQSpec, rfl⟩)

end PureShimura2.baseMultiplicity
