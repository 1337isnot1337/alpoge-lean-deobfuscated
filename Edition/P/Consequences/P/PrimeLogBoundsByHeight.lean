/- Reading edition
Identifies finite positive logarithms with weighted denominator multiplicities and uses
inversion to bound both numerator and denominator prime sums by logarithmic height.
-/

module
public import P.Consequences.R.RationalDistanceHeightAndOutlierReductions

@[expose] public section

namespace ArithmeticResults.AuxiliaryLemmas

open NumberField IsDedekindDomain StatementData

variable {F : Type} [Field F] [NumberField F]

private lemma posLog_eq_denominator_mul_log_norm (v : HeightOneSpectrum (𝓞 F)) (y : F) :
    Real.posLog (FinitePlace.mk v y) =
      (poleOrder v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rcases eq_or_ne y 0 with rfl | hy
  · simp [poleOrder]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation F y = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy)).symm⟩
  have hL : 0 < Real.log (Ideal.absNorm v.asIdeal) := Real.log_pos <| by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, poleOrder, hk,
    WithZero.log_exp]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [Real.posLog, Real.log_zpow]
  rcases le_or_gt 0 k with hkReal | hkReal
  · rw [max_eq_right (mul_nonneg (by exact_mod_cast hkReal) hL.le)]
    have hUpper13 : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hkReal
    rw [hUpper13]
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hkReal.le) hL.le),
      Int.toNat_eq_zero.2 hkReal.le]
    simp

private lemma denominatorPrimeLog_le_ht (y : F) : poleHeight y ≤ ht y := by
  unfold poleHeight ht
  gcongr
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum, NumberField.logHeight₁_eq]
  have h : ∀ w : FinitePlace F,
      (poleOrder (FinitePlace.equivHeightOneSpectrum w) y : ℝ) *
        Real.log (Ideal.absNorm (FinitePlace.equivHeightOneSpectrum w).asIdeal) =
        Real.posLog (w y) := fun w ↦ by
    rw [← posLog_eq_denominator_mul_log_norm]
    simp [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal]
  simp_rw [h]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma numeratorPrimeLog_eq_denominator_inv (y : F) : countingHeight y = poleHeight y⁻¹ := by
  simp [countingHeight, poleHeight, numeratorMultiplicity, poleOrder, map_inv₀, WithZero.log_inv]

theorem prime_log_height_bounds : PrimeLogHeightBounds := by
  intro F _ _ y
  refine ⟨denominatorPrimeLog_le_ht y, fun _ ↦ ?_⟩
  rw [numeratorPrimeLog_eq_denominator_inv, ← (by simp [ht, Height.logHeight₁_inv] : ht y⁻¹ = ht y)]
  exact denominatorPrimeLog_le_ht y⁻¹

end ArithmeticResults.AuxiliaryLemmas
