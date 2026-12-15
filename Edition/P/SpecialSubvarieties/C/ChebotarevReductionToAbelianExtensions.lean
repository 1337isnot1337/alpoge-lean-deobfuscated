/- Reading edition
Uses cyclic fixed fields and bounds for exceptional primes to deduce general Chebotarev
counting and least-prime estimates from abelian estimates, increasing the counting
constant by four.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.A.AbelianChebotarevBoundStatements
import P.SpecialSubvarieties.L.LogDiscriminantAndDegreeBounds
import P.SpecialSubvarieties.C.CyclicFixedFieldsAndClassDensities
import P.SpecialSubvarieties.C.CountingPrimesAboveFrobeniusClasses
import P.SpecialSubvarieties.F.FrobeniusPrimeContractionToFixedField
import P.SpecialSubvarieties.L.LiftingPrimeNormFrobeniusPrimes
import P.SpecialSubvarieties.E.ExceptionalPrimeIdealCountBounds
import P.Analytic.P.PrimeIdealNormBounds

namespace Deduction2

open NumberField IsDedekindDomain Chebotarev

noncomputable section

private theorem finite_height_one_primes_abs_norm_le (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (ChebyshevBounds.finite_primes_absNorm_le (K := F) ⌊x⌋₊).subset
  intro v hVMem
  exact Nat.le_floor hVMem.2

private theorem finite_primes_dvd_different (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem transfer_counting_error_bound {C T n z U A c errA errB2 logarithmicIntegral : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - logarithmicIntegral / n| ≤ C * T / n) (hULeA : U ≤ A)
    (hAU : A ≤ U + errA + errB2) (hB1 : n * errA ≤ 2 * T) (hErrBound11 : n * errB2 ≤ 2 * T) :
    |c - 1 / z * logarithmicIntegral| ≤ (C + 4) * (1 / z) * T := by
  have hc' : c = U * n / z := by rw [eq_div_iff hz.ne']; linarith
  have hsplit : c - 1 / z * logarithmicIntegral = (n / z) * (U - logarithmicIntegral / n) := by rw [hc']; field_simp
  have hdiff : |U - A| ≤ errA + errB2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hAbsErrorBound : |U - logarithmicIntegral / n| ≤ C * T / n + (errA + errB2) := by
    calc |U - logarithmicIntegral / n| ≤ |U - A| + |A - logarithmicIntegral / n| := abs_sub_le _ _ _
      _ ≤ (errA + errB2) + C * T / n := add_le_add hdiff habs
      _ = C * T / n + (errA + errB2) := by ring
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
  calc n / z * |U - logarithmicIntegral / n| ≤ (n / z) * (C * T / n + (errA + errB2)) := by gcongr
    _ = (C * T + (n * errA + n * errB2)) / z := by field_simp
    _ ≤ (C * T + (2 * T + 2 * T)) / z := by gcongr
    _ = (C + 4) * (1 / z) * T := by field_simp; ring

private theorem scaled_degree_error_le {n errA ratio4 sqrtX N T : ℝ} (hB1 : errA ≤ ratio4 * sqrtX) (hN : N = ratio4 * n)
    (hn : 0 ≤ n) (hsx : 0 ≤ sqrtX) (hNNonneg6 : 0 ≤ N) (hFinrankLe9 : sqrtX * N * 0.69 ≤ T) :
    n * errA ≤ 2 * T := by
  have h1 : n * errA ≤ sqrtX * N := by rw [hN]; nlinarith
  have h2 : 0 ≤ sqrtX * N := mul_nonneg hsx hNNonneg6
  nlinarith

private theorem scaled_discriminant_error_le {n errB2 lE ℓ sqrtX T size2 : ℝ} (hErrBound11 : errB2 * size2 ≤ lE) (hdisc : n * lE ≤ ℓ)
    (hn : 0 ≤ n) (hLENonneg : 0 ≤ errB2) (hlg : 0.69 < size2) (hSqrtLogLe3 : sqrtX * ℓ ≤ T) (hsx : 1 ≤ sqrtX)
    (hℓ : 0 ≤ ℓ) : n * errB2 ≤ 2 * T := by
  have h1 : n * errB2 * size2 ≤ ℓ := by nlinarith
  have h2 : n * errB2 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn hLENonneg]
  nlinarith

theorem chebotarev_counting_of_abelian {C : ℝ} (hC : 0 ≤ C) (h : abelianChebotarevCountingBound C) :
    chebotarevCountingBound (C + 4) := by
  intro K L _ _ _ _ _ _ σ x hx
  have hab := h (cyclicFixedField σ) L (gal_fixed_field_comm σ) (automorphismOverFixedField σ) x hx
  set E := cyclicFixedField σ with hE
  set n : ℕ := orderOf σ with hn
  set z : ℕ := Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) with hz
  set U : ℕ := (boundedFrobeniusPrimesAbove σ x).ncard with hU
  set fixedFieldPrimes : Set (HeightOneSpectrum (𝓞 E)) :=
    {w ∈ frobeniusPrimes (automorphismOverFixedField σ) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x} with hS2
  set nonprimeNormIdeals : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧ ¬ (Ideal.absNorm w.asIdeal).Prime} with hNonPrimeSet
  set differentDivisors : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | w.asIdeal ∣ differentIdeal ℤ (𝓞 E)} with hRamifiedSet
  have hA : primeIdealCount (frobeniusPrimes (automorphismOverFixedField σ)) x = fixedFieldPrimes.ncard := rfl
  have hUMulNEq : U * n = z * primeIdealCount (frobeniusPrimes σ) x := card_primes_above_mul_order σ x
  have hnpos : 0 < n := orderOf_pos σ
  have hzpos : 0 < z := Nat.card_pos
  have hSetFinite : fixedFieldPrimes.Finite := finite_height_one_primes_abs_norm_le _ _ x
  have hULeA : U ≤ fixedFieldPrimes.ncard := by
    rw [hU, ← (injOn_frobenius_contraction σ x).ncard_image]
    apply Set.ncard_le_ncard _ hSetFinite
    rintro _ ⟨Q, hQ, rfl⟩
    exact mapsTo_frobenius_contraction σ x hQ
  have hAU : fixedFieldPrimes.ncard ≤ U + nonprimeNormIdeals.ncard + differentDivisors.ncard := by
    have hsub : fixedFieldPrimes ⊆ (primeBelow2 E '' boundedFrobeniusPrimesAbove σ x ∪ nonprimeNormIdeals) ∪ differentDivisors := by
      rintro w ⟨hw, hwx⟩
      by_cases hp : (Ideal.absNorm w.asIdeal).Prime
      · by_cases hd : w.asIdeal ∣ differentIdeal ℤ (𝓞 E)
        · exact Or.inr hd
        · obtain ⟨Q, hQ, hQSpec28⟩ := exists_frobenius_lift_of_prime_norm w hw hp hd
          exact Or.inl (Or.inl ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.trans hwx⟩, hQSpec28⟩)
      · exact Or.inl (Or.inr ⟨hwx, hp⟩)
    have hfin : ((primeBelow2 E '' boundedFrobeniusPrimesAbove σ x ∪ nonprimeNormIdeals) ∪ differentDivisors).Finite :=
      (((finite_boundedFrobeniusPrimesAbove σ x).image _).union
        ((finite_height_one_primes_abs_norm_le E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (finite_primes_dvd_different E)
    calc fixedFieldPrimes.ncard ≤ ((primeBelow2 E '' boundedFrobeniusPrimesAbove σ x ∪ nonprimeNormIdeals) ∪ differentDivisors).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (primeBelow2 E '' boundedFrobeniusPrimesAbove σ x ∪ nonprimeNormIdeals).ncard + differentDivisors.ncard := Set.ncard_union_le _ _
      _ ≤ (primeBelow2 E '' boundedFrobeniusPrimesAbove σ x).ncard + nonprimeNormIdeals.ncard + differentDivisors.ncard := by
          gcongr; exact Set.ncard_union_le _ _
      _ ≤ U + nonprimeNormIdeals.ncard + differentDivisors.ncard := by
          gcongr; exact Set.ncard_image_le (finite_boundedFrobeniusPrimesAbove σ x)
  have hB1 : (nonprimeNormIdeals.ncard : ℝ) ≤ Module.finrank ℚ E * √x :=
    nonprime_norm_count_le E x (by linarith)
  have hErrBound11 : (differentDivisors.ncard : ℝ) * Real.log 2 ≤ logAbsDiscriminant E := different_count_mul_log_two_le E
  have hDensityEqInvZ : conjugacyClassDensity σ = 1 / (z : ℝ) := class_density_eq_inv_centralizer σ
  have hFixedDensityEqInvN : conjugacyClassDensity (automorphismOverFixedField σ) = 1 / (n : ℝ) := by
    rw [class_density_of_comm (gal_fixed_field_comm σ), card_gal_fixed_field_eq_order]
  have hFinrankTower : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ E * n := by
    rw [finrank_eq_fixed_field_mul_order σ]; push_cast; ring
  have hdisc : (n : ℝ) * logAbsDiscriminant E ≤ logAbsDiscriminant L := by
    have := finrank_mul_logAbsDiscr_le E L
    rwa [finrank_fixed_field_eq_order] at this
  have hℓ : 0 ≤ logAbsDiscriminant L := logAbsDiscriminant_nonneg L
  have hLogTwoLower : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
  have hNNonneg6 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) with hT
  have hSqrtLogLe3 : √x * logAbsDiscriminant L ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg hNNonneg6 (le_trans (Real.log_nonneg (by norm_num)) hLogTwoLeLogX)]
  have hFinrankLe9 : √x * Module.finrank ℚ L * 0.69 ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) hNNonneg6]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hCastZPos : (0 : ℝ) < z := by exact_mod_cast hzpos
  have habs : |(fixedFieldPrimes.ncard : ℝ) - logarithmicIntegral x / n| ≤ C * T / n := by
    have e1 : conjugacyClassDensity (automorphismOverFixedField σ) * logarithmicIntegral x = logarithmicIntegral x / n := by rw [hFixedDensityEqInvN]; ring
    have e2 : C * conjugacyClassDensity (automorphismOverFixedField σ) * √x *
        (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) = C * T / n := by rw [hFixedDensityEqInvN, hT]; ring
    rw [← hA, ← e1, ← e2]; exact hab
  have hCastULeCard : (U : ℝ) ≤ fixedFieldPrimes.ncard := by exact_mod_cast hULeA
  have hCastCardUpper : (fixedFieldPrimes.ncard : ℝ) ≤ U + nonprimeNormIdeals.ncard + differentDivisors.ncard := by exact_mod_cast hAU
  have hcz : (primeIdealCount (frobeniusPrimes σ) x : ℝ) * z = U * n := by
    have : (U : ℝ) * n = z * primeIdealCount (frobeniusPrimes σ) x := by exact_mod_cast hUMulNEq
    linarith
  have hNonPrimeBound : (n : ℝ) * nonprimeNormIdeals.ncard ≤ 2 * T := scaled_degree_error_le hB1 hFinrankTower hnR.le (Real.sqrt_nonneg x) hNNonneg6 hFinrankLe9
  have hRamifiedBound : (n : ℝ) * differentDivisors.ncard ≤ 2 * T :=
    scaled_discriminant_error_le hErrBound11 hdisc hnR.le (Nat.cast_nonneg _) hLogTwoLower hSqrtLogLe3 hsx hℓ
  rw [hDensityEqInvZ]
  have hgoal : (C + 4) * (1 / (z : ℝ)) * √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) =
      (C + 4) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact transfer_counting_error_bound hC hnR hCastZPos hcz habs hCastULeCard hCastCardUpper hNonPrimeBound hRamifiedBound

theorem least_frobenius_prime_of_abelian {C : ℝ} (hC : 0 ≤ C) (h : abelianLeastFrobeniusPrimeBound C) :
    leastFrobeniusPrimeBound C := by
  intro K L _ _ _ _ _ _ σ hn
  obtain ⟨w, hw, hp, hd, hle⟩ := h (cyclicFixedField σ) L (gal_fixed_field_comm σ) (automorphismOverFixedField σ) hn
  have hd' := not_dvd_different_of_norm_not_dvd (L := L) w hd
  obtain ⟨Q, hQ, hQSpec28⟩ := exists_frobenius_lift_of_prime_norm w hw hp hd'
  have hnorm := frobenius_contraction_absNorm hQ
  rw [hQSpec28] at hnorm
  refine ⟨primeBelow2 K Q, ⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, ?_, ?_⟩
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K))).Prime
    rw [← hnorm]; exact hp
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ C * logAbsDiscriminant L ^ 2
    rw [← hnorm]; exact hle

end

end Deduction2
