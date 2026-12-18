/- Reading edition
Proves that every nonzero ideal contains a nonzero element with all infinite-place
absolute values below t when the ideal norm, discriminant, and degree satisfy the
stated strict inequality. It then packages the bound with absolute values at most
exp (discriminantHeightBound F d) times the ideal norm to the power 1 / d, where
d is the field degree.
-/

module
public import P.Roth.D.DiscriminantControlledArithmeticBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ArithmeticCore
open scoped NNReal nonZeroDivisors

theorem exists_nonzero_mem_ideal_forall_infinitePlace_lt {F : Type} [Field F] [NumberField F] (U : Ideal (𝓞 F)) (hU : U ≠ ⊥)
    (t : ℝ≥0) (ht : (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F <
      (t : ℝ) ^ Module.finrank ℚ F) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) < t := by
  classical
  have hUNe : U ≠ 0 := by rwa [Ideal.zero_eq_bot]
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    FractionalIdeal.mk0 F ⟨U, mem_nonZeroDivisors_of_ne_zero hUNe⟩
  have hM : minkowskiBound F I = ENNReal.ofReal ((Ideal.absNorm U : ℝ) *
      ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) * 2 ^ Module.finrank ℚ F) := by
    rw [← ENNReal.ofReal_toReal (minkowskiBound_lt_top F I).ne]
    congr 1
    simp_rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_ofNat, mixedEmbedding.finrank]
    rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))]
    simp only [I, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hV : volume (convexBodyLT F (fun _ ↦ t)) =
      ENNReal.ofReal ((convexBodyLTFactor F : ℝ) * (t : ℝ) ^ Module.finrank ℚ F) := by
    rw [convexBodyLT_volume]
    simp only [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
    rw [← NNReal.coe_pow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    simp only [ENNReal.coe_mul, ENNReal.coe_pow]
  have hcf : (1 : ℝ) ≤ convexBodyLTFactor F := by exact_mod_cast one_le_convexBodyLTFactor F
  have h2 : (2 : ℝ)⁻¹ ^ nrComplexPlaces F ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA : (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F ≤ (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F := by
    have h0 : 0 ≤ √|(discr F : ℝ)| := Real.sqrt_nonneg _
    calc (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
          2 ^ Module.finrank ℚ F ≤ (Ideal.absNorm U : ℝ) * (1 * √|(discr F : ℝ)|) *
          2 ^ Module.finrank ℚ F := by gcongr
      _ = (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ Module.finrank ℚ F := by ring
  have hNonneg : 0 ≤ (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F := by positivity
  have htPow : 0 ≤ (t : ℝ) ^ Module.finrank ℚ F := by positivity
  have hlt : (Ideal.absNorm U : ℝ) * ((2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)|) *
      2 ^ Module.finrank ℚ F < (convexBodyLTFactor F : ℝ) * (t : ℝ) ^ Module.finrank ℚ F :=
    (hA.trans_lt ht).trans_le (le_mul_of_one_le_left htPow hcf)
  have h : minkowskiBound F I < volume (convexBodyLT F (fun _ ↦ t)) := by
    rw [hM, hV]
    exact (ENNReal.ofReal_lt_ofReal_iff (hNonneg.trans_lt hlt)).mpr hlt
  obtain ⟨a, ha, hnz, hw⟩ := exists_ne_zero_mem_ideal_lt F I h
  have ha' : a ∈ (U : FractionalIdeal (𝓞 F)⁰ F) := ha
  obtain ⟨u, hu, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp ha'
  refine ⟨u, hu, ?_, fun w ↦ ?_⟩
  · rintro rfl
    exact hnz (by simp)
  · simpa using hw w

theorem small_ideal_element : SmallNonzeroIdealElement := by
  intro d F _ _ hd U hU
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hN : (0 : ℝ) < Ideal.absNorm U := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hU)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  have hs : (d : ℝ) + 1 + Real.log |(discr F : ℝ)| ≤ discriminantHeightBound F d := by
    unfold discriminantHeightBound discriminantHeightConstant
    push_cast
    have hk : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg hL hk]
  have hExpBound : (2 : ℝ) ^ d * √|(discr F : ℝ)| < Real.exp (discriminantHeightBound F d) := by
    have h1 : √|(discr F : ℝ)| ≤ |(discr F : ℝ)| := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have h2 : (2 : ℝ) ^ d ≤ Real.exp d := by
      have := Real.exp_nat_mul 1 d
      rw [mul_one] at this
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) he.le d
    calc (2 : ℝ) ^ d * √|(discr F : ℝ)| ≤ Real.exp d * |(discr F : ℝ)| :=
          mul_le_mul h2 h1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ < Real.exp d * |(discr F : ℝ)| * Real.exp 1 :=
          lt_mul_of_one_lt_right (mul_pos (Real.exp_pos _) (by linarith)) (by linarith)
      _ = Real.exp ((d : ℝ) + 1 + Real.log |(discr F : ℝ)|) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
          ring
      _ ≤ Real.exp (discriminantHeightBound F d) := Real.exp_le_exp.mpr hs
  have hB0 : 0 ≤ Real.exp (discriminantHeightBound F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d) := by positivity
  have hPowEq : (Real.exp (discriminantHeightBound F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)) ^ d =
      Real.exp (discriminantHeightBound F d) ^ d * Ideal.absNorm U := by
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hN.le (by omega)]
  have hExpLe : Real.exp (discriminantHeightBound F d) ≤ Real.exp (discriminantHeightBound F d) ^ d :=
    le_self_pow₀ (Real.one_le_exp (by linarith)) (by omega)
  obtain ⟨u, hu, hu0, hlt⟩ := exists_nonzero_mem_ideal_forall_infinitePlace_lt U hU
    (Real.toNNReal (Real.exp (discriminantHeightBound F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d))) (by
      rw [Real.coe_toNNReal _ hB0, hd, hPowEq]
      calc (Ideal.absNorm U : ℝ) * √|(discr F : ℝ)| * 2 ^ d
            = ((2 : ℝ) ^ d * √|(discr F : ℝ)|) * Ideal.absNorm U := by ring
        _ < Real.exp (discriminantHeightBound F d) * Ideal.absNorm U := mul_lt_mul_of_pos_right hExpBound hN
        _ ≤ Real.exp (discriminantHeightBound F d) ^ d * Ideal.absNorm U := mul_le_mul_of_nonneg_right hExpLe hN.le)
  refine ⟨u, hu, hu0, fun w ↦ ?_⟩
  have h := hlt w
  rw [Real.coe_toNNReal _ hB0] at h
  exact h.le

end ArithmeticCore.Roth2.Subspace2
