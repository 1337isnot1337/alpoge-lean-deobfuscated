/- Reading edition
Combines series and height estimates to bound the image of a Laurent series under an
automorphism normalizing another series to a monomial.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.T.TruncatedPowerSeriesSeminorms
import P.GeometricBounds.N.NormalizationConvolutionBounds
import P.GeometricBounds.L.LaurentAutomorphismSubstitution
import P.GeometricBounds.I.ImplicitPowerSeriesRadiusBound

noncomputable section

open scoped LaurentSeries
open PowerSeries Finset
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

open TruncatedWeightedSeminorm NormalizationConvolution LaurentAutomorphismAction IntegralSpecializationBound

private theorem le_iterate_ex (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    unfold ex
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

theorem monomial_normalization_of_estimates : MonomialNormalizationStep := by
  intro hS _ R _ ν a s t y z Φ ha hHas hat hLower hNuLe12 hΦ hImageY hy hz
  obtain ⟨W, V, hWV, hAux, hWBound, hVBound⟩ := exists_inverse_series_for_monomials hΦ
  have hΦs : IsLeadingScaledAuto (1 : Rˣ)⁻¹ Φ.symm := (((hS.base2 R).2 1).2 Φ hΦ).1
  have hCoeffLtZero : ∀ m < -(a : ℤ), (single (-(a : ℤ)) (1 : R) : R⸨X⸩).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne hm.ne]
  have hy' := hΦs (-(a : ℤ)) _ hCoeffLtZero
  rw [← hImageY, AlgEquiv.symm_apply_apply] at hy'
  obtain ⟨unitY, hya⟩ := hy'
  simp only [inv_one, one_zpow, Units.val_one, one_mul] at hya
  set E : PowerSeries R := PowerSeries.mk fun k => y.coeff ((k : ℤ) - a) with hEEq
  have hyEq : y = single (-(a : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R E := by
    ext m
    rw [coeff_single_mul_of_power_series]
    split_ifs with hm
    · rw [hEEq, PowerSeries.coeff_mk]
      congr 1
      omega
    · exact unitY m (by omega)
  have hMulYEq : single (a : ℤ) 1 * y = HahnSeries.ofPowerSeries ℤ R E := by
    rw [hyEq, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have hPhiPowerSeries : Φ (HahnSeries.ofPowerSeries ℤ R E) = HahnSeries.ofPowerSeries ℤ R (W ^ a) := by
    rw [← hMulYEq, map_mul, hWBound a, hImageY, mul_right_comm, HahnSeries.single_mul_single]
    simp
  have heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k) := fun n => by
    rw [← automorphism_power_series_coeff hΦ hWBound E n, hPhiPowerSeries, HahnSeries.ofPowerSeries_apply_coeff]
  have hE : ∀ k, ν (coeff k E) ≤ 2 ^ (s * (s + 1)) * ((2 : ℝ) ^ s) ^ k := by
    intro k
    rw [hEEq, PowerSeries.coeff_mk]
    have h1 := hy.2 (k + s - a)
    have hcast : (((k + s - a : ℕ) : ℤ) - s) = (k : ℤ) - a := by omega
    rw [hcast] at h1
    refine h1.trans ?_
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : k + s - a + 1 ≤ (s + 1) + k := by omega
    calc s * (k + s - a + 1) ≤ s * ((s + 1) + k) := Nat.mul_le_mul_left _ this
      _ = s * (s + 1) + s * k := by ring
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hBound := implicit_series_weight_le_half ν hLower ha hat hNuLe12 hOneLeTwoPow (one_le_pow₀ (by norm_num)) hOneLeTwoPow hAux hE heq
  set K : ℝ := 32 * a ^ 2 * ((2 : ℝ) ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s with hKEq
  have hK : 0 < K := by positivity
  have hScaledBound := coeff_pow_and_inverse_pow_bound ν hLower (r := 1 / K) (by positivity) hWV hAux hBound
  have hsS : s ≤ ex^[6] s := le_iterate_ex 6 s
  have hCoeffBound := (hΦ (-(s : ℤ)) z hz.1).1
  refine ⟨fun n hn => hCoeffBound n (by omega), fun w => ?_⟩
  by_cases hm : (w : ℤ) - (ex^[6] s : ℕ) < -(s : ℤ)
  · rw [hCoeffBound _ hm, map_zero]
    positivity
  replace hm := not_lt.mp hm
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (w : ℤ) - (ex^[6] s : ℕ) = (p : ℤ) - s := ⟨((w : ℤ) - (ex^[6] s : ℕ) + s).toNat, by omega⟩
  have hpLeW : p ≤ w := by omega
  rw [automorphism_coeff_eq_finite_sum hΦ z hz.1 (lt_add_one _), hp]
  have hSumEq : ∑ n ∈ Ico (-(s : ℤ)) ((p : ℤ) - s + 1), z.coeff n * (Φ (single n 1)).coeff ((p : ℤ) - s) =
      ∑ q ∈ range (p + 1), z.coeff ((q : ℤ) - s) * (Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s) := by
    symm
    refine Finset.sum_nbij' (fun q : ℕ => (q : ℤ) - s) (fun n => (n + s).toNat) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_range, mem_Ico] at hq ⊢
      omega
    · intro n hn
      simp only [mem_range, mem_Ico] at hn ⊢
      omega
    · intro q _
      simp
    · intro n hn
      simp only [mem_Ico] at hn
      omega
    · intro q _
      rfl
  have hCoeffNuBound : ∀ q ≤ p, ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s)) ≤ 2 ^ (q + s) * K ^ (p - q) := by
    intro q hq
    have hPowerSeriesInd : ∀ j ≤ q + s, ∀ P : PowerSeries R, (∀ n, ν (coeff n P) ≤ 2 ^ j / (1 / K) ^ n) →
        ν (coeff (p - q) P) ≤ 2 ^ (q + s) * K ^ (p - q) := by
      intro j hj P hP
      refine (hP _).trans ?_
      rw [one_div, inv_pow, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    by_cases hqs : s ≤ q
    · have hn : ((q : ℤ) - s) = ((q - s : ℕ) : ℤ) := by omega
      rw [hn, hWBound, coeff_single_mul_of_power_series]
      simp only [show ((q - s : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - ((q - s : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact hPowerSeriesInd (q - s) (by omega) _ fun n => (hScaledBound (q - s) n).1
    · have hn : ((q : ℤ) - s) = -((s - q : ℕ) : ℤ) := by omega
      rw [hn, hVBound, coeff_single_mul_of_power_series]
      simp only [show -((s - q : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - -((s - q : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact hPowerSeriesInd (s - q) (by omega) _ fun n => (hScaledBound (s - q) n).2
  rw [hSumEq]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans ?_
  refine (Finset.sum_le_sum fun q hq => ?_).trans ((real_convolution_le_pow_iterate s a p hHas).trans ?_)
  · have hq' : q ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hq)
    refine (map_mul_le_mul ν _ _).trans ?_
    have h1 : ν (z.coeff ((q : ℤ) - s)) ≤ 2 ^ (s * (q + 1)) := hz.2 q
    have h2 := hCoeffNuBound q hq'
    calc ν (z.coeff ((q : ℤ) - s)) * ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s))
        ≤ 2 ^ (s * (q + 1)) * (2 ^ (q + s) * K ^ (p - q)) :=
          mul_le_mul h1 h2 (apply_nonneg _ _) (by positivity)
      _ = _ := by rw [hKEq]; ring
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
