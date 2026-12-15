/- Reading edition
Transfers the uniform shifted prime-sum bounds for a Galois field to a corresponding
estimate with exponent 1/2 for any intermediate field.
-/

module

public import P.ZeroEstimates.S.SharePrimeSeriesHolomorphicExtension
public import P.ZeroEstimates.D.DedekindZetaExponentialPrimeExpansion
public import P.ZeroEstimates.F.FrobeniusSharesAndSplittingCounts
public import P.ZeroEstimates.S.SplitPrimesLogDensityAndDyadicBound
public import P.ZeroEstimates.P.PrimeSupportedDirichletSeries
public import P.ZeroEstimates.H.HolomorphicHalfPlaneGluing
public import P.ZeroEstimates.D.DedekindZetaZeroFreeHalfPlaneCriterion

@[expose] public section

namespace ZeroEstimates

open Complex LSeries NumberField

open scoped Classical in
theorem intermediate_bound_of_galois_bound (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shareKernelBound (frobeniusShare L) (splitPrimes L) δ) :
    hasZeroFreeHalfPlane K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set fixingAutos : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have hCardEqM : fixingAutos.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [fixingAutos])
  have hm0 : 0 < m := Nat.card_pos
  have hnPos : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  obtain ⟨hhNonneg, hSumLeOne, -⟩ := frobeniusShare_isShare L
  have hSubsetSumLeOne : ∀ p, ∑ c ∈ fixingAutos, frobeniusShare L c p ≤ 1 := fun p =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ fixingAutos)
      fun c _ _ => hhNonneg c p).trans (hSumLeOne p)
  have hWeightLeOne2 : ∀ c p, frobeniusShare L c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c _ => hhNonneg c p) (Finset.mem_univ c)).trans (hSumLeOne p)
  set D : ℕ := (discr L).natAbs
  have hD0 : D ≠ 0 := by simp [D, discr_ne_zero]
  set S : Finset ℕ := Finset.range (D + 1)
  set r : ℕ → ℝ := fun p => (primesOfNormCount K p : ℝ) with hr
  have hRPrimeEq : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ fixingAutos, frobeniusShare L c p := by
    intro p hp hpNotDvdD
    exact primesOfNormCount_eq_share_sum L K hp (fun hd => hpNotDvdD (Int.natCast_dvd.1 hd))
  have hoff : ∀ p ∉ S, p.Prime → r p - n / m * ∑ c ∈ fixingAutos, frobeniusShare L c p = 0 := by
    intro p hpS hp
    have hpNotDvdD : ¬ p ∣ D := fun hd => hpS (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd)))
    rw [hRPrimeEq p hp hpNotDvdD, sub_self]
  set fK : ℕ → ℂ := primeRestriction fun p => (primesOfNormCount K p : ℂ) with hfK
  set a : (L ≃ₐ[ℚ] L) → ℕ → ℂ := fun c => primeRestriction fun p => (frobeniusShare L c p : ℂ) with ha
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ fixingAutos, frobeniusShare L c p : ℝ) : ℂ) with hg
  have hGZeroOffS : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hoff p hpS hp, ofReal_zero]
  have hPrimeNormBound : ∀ p, p.Prime → ‖(primesOfNormCount K p : ℂ)‖ ≤ n + ∑ q ∈ S, r q := by
    intro p hp
    rw [norm_natCast]
    change r p ≤ _
    have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
    by_cases hpNotDvdD : p ∣ D
    · have hpS : p ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hpNotDvdD))
      have := Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) hpS
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [hRPrimeEq p hp hpNotDvdD]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) hm1
      have := mul_le_mul_of_nonneg_left (hSubsetSumLeOne p) (div_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg m))
      linarith
  have hab : ∀ c p, p.Prime → ‖(frobeniusShare L c p : ℂ)‖ ≤ 1 := fun c p _ => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (hhNonneg c p)]
    exact hWeightLeOne2 c p
  have hsplit : logMul fK = (n / m : ℂ) • (∑ c ∈ fixingAutos, logMul (a c)) + logMul (primeRestriction g) := by
    funext k
    simp only [logMul, hfK, ha, hg, primeRestriction, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    split_ifs with hk
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  have hLogMulEq : logMul (primeRestriction g) = primeRestriction fun p => log p * g p := by
    funext k
    simp only [logMul, primeRestriction]
    split_ifs <;> simp
  have hLogMulGZeroOffS : ∀ p ∉ S, p.Prime → log p * g p = 0 := fun p hpS hp => by rw [hGZeroOffS p hpS hp, mul_zero]
  have hE : Differentiable ℂ (LSeries (logMul (primeRestriction g))) := by
    rw [hLogMulEq]
    exact prime_lSeries_differentiable_of_finite hLogMulGZeroOffS
  have hQ := isLogDenseModuli_splitPrimes L
  have hLAux8 := frobeniusShare_isShare L
  have hcont : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧
        ∀ w : ℂ, 1 < w.re → G w = LSeries (logMul fK) w - 1 / (w - 1) := by
    intro δ hδ hDeltaAux
    choose u hud hu using fun c =>
      exists_holomorphic_share_prime_series hLAux8 hQ hδ hDeltaAux.le (h δ hδ hDeltaAux) c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ fixingAutos, u c w + LSeries (logMul (primeRestriction g)) w, ?_, ?_⟩
    · exact ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hE.differentiableOn
    · intro w hw
      have hsa : ∀ c, LSeriesSummable (logMul (a c)) w := fun c =>
        prime_logMul_lSeries_summable (hab c) hw
      have hsg : LSeriesSummable (logMul (primeRestriction g)) w :=
        prime_logMul_lSeries_summable (prime_norm_le_sum_of_finite_support hGZeroOffS) hw
      have huc : ∀ c, LSeries (logMul (a c)) w = u c w + 1 / (n : ℂ) / (w - 1) := fun c => by
        have e1 := prime_tsum_eq_lSeries (fun k => (frobeniusShare L c k * Real.log k : ℂ)) w
        have e2 := logMul_prime_restriction (frobeniusShare L c)
        rw [hu c w hw, hcard, e1, show a c = primeRestriction fun k => (frobeniusShare L c k : ℂ) from rfl, e2]
        ring
      rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) hsg, LSeries_smul,
        LSeries_sum fun c _ => hsa c]
      simp only [huc, Finset.sum_add_distrib, Finset.sum_const, hCardEqM, nsmul_eq_mul]
      have hw1 : w - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hnPos.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
      ring
  obtain ⟨G, hGProperty, hGAux⟩ := exists_extension_re_gt_half hcont
  obtain ⟨auxFunction, hHAux, hζ⟩ := dedekindZeta_eq_exp_prime_sum K
  have habs : abscissaOfAbsConv fK ≤ 1 := prime_abscissa_of_abs_conv_le_one hPrimeNormBound
  refine hasZeroFreeHalfPlane_half_of_exp_rep K (P := LSeries fK) (h := auxFunction) (G := G) hHAux hGProperty
    (fun w hw => ?_) (fun w hw => ?_)
  · have hd := LSeries_hasDerivAt (f := fK) (s := w) (habs.trans_lt (by exact_mod_cast hw))
    convert hd using 1
    rw [hGAux w hw]
    ring
  · have hSeriesEq := prime_tsum_eq_lSeries (fun k => (primesOfNormCount K k : ℂ)) w
    rw [hζ w hw, hSeriesEq]

end ZeroEstimates
