/- Reading edition
Combines large and small argument estimates to extend the abelian Frobenius counting bound
to arbitrary Galois extensions, increasing the constant by one half.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.A.AbelianChebotarevBoundStatements
import P.SpecialSubvarieties.L.LogDiscriminantAndDegreeBounds
import P.SpecialSubvarieties.C.ChebotarevReductionToAbelianExtensions
import P.SpecialSubvarieties.C.CyclicFixedFieldsAndClassDensities
import P.SpecialSubvarieties.E.ExceptionalPrimeIdealCountBounds
import P.SpecialSubvarieties.C.CountingPrimesAboveFrobeniusClasses
import P.SpecialSubvarieties.F.FrobeniusPrimeContractionToFixedField
import P.SpecialSubvarieties.L.LiftingPrimeNormFrobeniusPrimes
import P.SpecialSubvarieties.F.FrobeniusPrimePowerCountingBound
import P.SpecialSubvarieties.S.SmallRangePrimePowerAndIntegralBounds

namespace Deduction2
namespace ExplicitEstimates

open NumberField IsDedekindDomain

private theorem finite_primes_norm_le (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (ChebyshevBounds.finite_primes_absNorm_le (K := F) ⌊x⌋₊).subset
  intro v hVMem
  exact Nat.le_floor hVMem.2

private theorem finite_primes_dvd_different2 (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem transfer_scaled_count_error {C T n z U A c errA errB2 logarithmicIntegral : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - logarithmicIntegral / n| ≤ C * T / n) (hULeA : U ≤ A)
    (hAU : A ≤ U + errA + errB2) (hB : n * errA + n * errB2 ≤ T / 2) :
    |c - 1 / z * logarithmicIntegral| ≤ (C + 1 / 2) * (1 / z) * T := by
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
    _ ≤ (C * T + T / 2) / z := by gcongr
    _ = (C + 1 / 2) * (1 / z) * T := by field_simp

private theorem exceptional_terms_le_half_error {n errA errB2 ratio4 lE sqrtX N T size2 ℓ lx : ℝ} (hB1 : errA ≤ ratio4 * sqrtX)
    (hN : N = ratio4 * n) (hn : 0 ≤ n) (hsx : 31 ≤ sqrtX) (hNNonneg6 : 0 ≤ N)
    (hErrBound11 : errB2 * size2 ≤ lE) (hdisc : n * lE ≤ ℓ) (hLENonneg : 0 ≤ errB2) (hlg : 0.69 < size2)
    (hℓ : 0 ≤ ℓ) (hLogX : 6.2 ≤ lx) (hT : T = sqrtX * (ℓ + N * lx)) :
    n * errA + n * errB2 ≤ T / 2 := by
  have h1 : n * errA ≤ sqrtX * N := by rw [hN]; nlinarith
  have h2 : n * errB2 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn hLENonneg]
  have h3 : 0 ≤ sqrtX * N := mul_nonneg (by linarith) hNNonneg6
  have h4 : sqrtX * N * 6.2 ≤ sqrtX * N * lx := by nlinarith
  have h5 : 31 * ℓ ≤ sqrtX * ℓ := by nlinarith
  rw [hT]
  nlinarith

open Chebotarev in
private theorem chebotarev_bound_large_of_abelian {C : ℝ} (h : abelianChebotarevCountingBound C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx0 : 1000 ≤ x) :
    |(primeIdealCount (frobeniusPrimes σ) x : ℝ) - conjugacyClassDensity σ * logarithmicIntegral x| ≤
      (C + 1 / 2) * conjugacyClassDensity σ * √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) := by
  have hx : 2 ≤ x := by linarith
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
  have hFinite : fixedFieldPrimes.Finite := finite_primes_norm_le _ _ x
  have hULeA : U ≤ fixedFieldPrimes.ncard := by
    rw [hU, ← (injOn_frobenius_contraction σ x).ncard_image]
    apply Set.ncard_le_ncard _ hFinite
    rintro _ ⟨Q, hQ, rfl⟩
    exact mapsTo_frobenius_contraction σ x hQ
  have hAU : fixedFieldPrimes.ncard ≤ U + nonprimeNormIdeals.ncard + differentDivisors.ncard := by
    have hsub : fixedFieldPrimes ⊆ (primeBelow2 E '' boundedFrobeniusPrimesAbove σ x ∪ nonprimeNormIdeals) ∪ differentDivisors := by
      rintro w ⟨hw, hwx⟩
      by_cases hp : (Ideal.absNorm w.asIdeal).Prime
      · by_cases hd : w.asIdeal ∣ differentIdeal ℤ (𝓞 E)
        · exact Or.inr hd
        · obtain ⟨Q, hQ, hQSpec⟩ := exists_frobenius_lift_of_prime_norm w hw hp hd
          exact Or.inl (Or.inl ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.trans hwx⟩, hQSpec⟩)
      · exact Or.inl (Or.inr ⟨hwx, hp⟩)
    have hfin : ((primeBelow2 E '' boundedFrobeniusPrimesAbove σ x ∪ nonprimeNormIdeals) ∪ differentDivisors).Finite :=
      (((finite_boundedFrobeniusPrimesAbove σ x).image _).union
        ((finite_primes_norm_le E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (finite_primes_dvd_different2 E)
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
  have hLogX : 6.2 ≤ Real.log x := by
    have e : Real.log ((2 : ℝ) ^ 9) = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have : Real.log ((2 : ℝ) ^ 9) ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsx : 31 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hNNonneg6 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) with hT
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
  have hB : (n : ℝ) * nonprimeNormIdeals.ncard + n * differentDivisors.ncard ≤ T / 2 :=
    exceptional_terms_le_half_error hB1 hFinrankTower hnR.le hsx hNNonneg6 hErrBound11 hdisc (Nat.cast_nonneg _) hLogTwoLower hℓ hLogX hT
  rw [hDensityEqInvZ]
  have hgoal : (C + 1 / 2) * (1 / (z : ℝ)) * √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) =
      (C + 1 / 2) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact transfer_scaled_count_error hnR hCastZPos hcz habs hCastULeCard hCastCardUpper hB

open Chebotarev in
private theorem chebotarev_bound_small {C : ℝ} (hC : 3 / 2 ≤ C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx : 2 ≤ x) (hx' : x ≤ 1000) :
    |(primeIdealCount (frobeniusPrimes σ) x : ℝ) - conjugacyClassDensity σ * logarithmicIntegral x| ≤
      (C + 1 / 2) * conjugacyClassDensity σ * √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) := by
  have hcd : 0 ≤ conjugacyClassDensity σ := by unfold conjugacyClassDensity; positivity
  have hN1 : (1 : ℝ) ≤ Module.finrank ℚ L :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hℓ : 0 ≤ logAbsDiscriminant L := logAbsDiscriminant_nonneg L
  have hP := prime_power_count_le_of_le_3000 x hx (by linarith)
  have hLowerEst := frobenius_count_le_prime_power_count σ x (by linarith)
  have hUpperEst := logarithmicIntegral_le_of_le_3000 x hx (by linarith)
  have hLogIntegralNonneg : 0 ≤ logarithmicIntegral x := by
    unfold logarithmicIntegral
    apply intervalIntegral.integral_nonneg hx
    intro u hu
    have : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    positivity
  have hc0 : (0 : ℝ) ≤ primeIdealCount (frobeniusPrimes σ) x := Nat.cast_nonneg _
  have hM : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have hDensityRankNonneg : 0 ≤ conjugacyClassDensity σ * Module.finrank ℚ L := mul_nonneg hcd (by linarith)
  have hA : (primeIdealCount (frobeniusPrimes σ) x : ℝ) ≤
      conjugacyClassDensity σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) :=
    hLowerEst.trans (mul_le_mul_of_nonneg_left hP hDensityRankNonneg)
  have hB : conjugacyClassDensity σ * logarithmicIntegral x ≤
      conjugacyClassDensity σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) := by
    have h1 : conjugacyClassDensity σ * logarithmicIntegral x ≤ conjugacyClassDensity σ * (3 / 2 * √x * Real.log x) :=
      mul_le_mul_of_nonneg_left hUpperEst hcd
    nlinarith [mul_nonneg (mul_nonneg hcd hM) (sub_nonneg.mpr hN1)]
  have hR : conjugacyClassDensity σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) ≤
      (C + 1 / 2) * conjugacyClassDensity σ * √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) := by
    have e : (C + 1 / 2) * conjugacyClassDensity σ * √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x) -
        conjugacyClassDensity σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) =
        (C + 1 / 2) * (conjugacyClassDensity σ * √x * logAbsDiscriminant L) +
          (C - 1) * (conjugacyClassDensity σ * √x * Module.finrank ℚ L * Real.log x) := by ring
    have h1 : 0 ≤ conjugacyClassDensity σ * √x * logAbsDiscriminant L := by positivity
    have h2 : 0 ≤ conjugacyClassDensity σ * √x * Module.finrank ℚ L * Real.log x := by positivity
    have h3 : 0 ≤ (C + 1 / 2) * (conjugacyClassDensity σ * √x * logAbsDiscriminant L) :=
      mul_nonneg (by linarith) h1
    have h4 : 0 ≤ (C - 1) * (conjugacyClassDensity σ * √x * Module.finrank ℚ L * Real.log x) :=
      mul_nonneg (by linarith) h2
    linarith
  have hDensityMulNonneg : 0 ≤ conjugacyClassDensity σ * logarithmicIntegral x := mul_nonneg hcd hLogIntegralNonneg
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem chebotarev_bound_of_abelian {C : ℝ} (hC : 3 / 2 ≤ C) (h : abelianChebotarevCountingBound C) :
    chebotarevCountingBound (C + 1 / 2) := by
  intro K L _ _ _ _ _ _ σ x hx
  rcases le_or_gt 1000 x with h1 | h1
  · exact chebotarev_bound_large_of_abelian h K L σ x h1
  · exact chebotarev_bound_small hC K L σ x hx h1.le

end ExplicitEstimates
end Deduction2
