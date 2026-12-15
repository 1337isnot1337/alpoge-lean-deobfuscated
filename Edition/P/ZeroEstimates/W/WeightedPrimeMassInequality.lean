/- Reading edition
Combines weight, scale chain, and small-error hypotheses to bound a weighted mass quantity
by N times a weighted sum of perturbed profile and threshold contributions.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.WeightedMassTransfer

theorem weighted_mass_le_profile_sum {ι : Type} (S : Finset ι) (wt mass3 : ι → ℝ) {T β N z ε supportedSet slotDegree E₀ hNKappaNonneg : ℝ} {k : ℕ}
    (hT : 2 ≤ T) (hExpNonneg3 : 1 ≤ supportedSet) (hCPowLe : supportedSet ^ 10 ≤ T) (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hN : 1 ≤ N) (hLower22 : 1 ≤ hNKappaNonneg) (hzNonneg4 : 0 ≤ z) (hz : z ≤ T) (hε : 0 ≤ ε)
    (hwt : ∀ p ∈ S, 0 ≤ wt p) (hWeightNonneg12 : ∀ p ∈ S, 0 ≤ mass3 p)
    (hErrorNonneg12 : 0 ≤ E₀) (hDistLeE2 : E₀ ≤ ((T ^ k) ^ 5)⁻¹ * Real.sqrt (hNKappaNonneg * N)) (hSlotNe2 : 0 ≤ slotDegree)
    (hSlotLe3 : slotDegree ≤ ∑ p ∈ S, wt p * (min (mass3 p) (β * T) * Real.sqrt (hNKappaNonneg * N * z))) :
    30 * ((T ^ k) ^ 20)⁻¹ * slotDegree + 10 * supportedSet * (2 * (4 * supportedSet * (ε + 1 / T ^ 20) * Real.sqrt (hNKappaNonneg * N)) +
        30 * ((T ^ k) ^ 20)⁻¹ + E₀ + ((T ^ k) ^ 20)⁻¹) * slotDegree ≤
      N * ∑ p ∈ S, wt p * (hNKappaNonneg * (80 * supportedSet ^ 2 * ε * mass3 p * Real.sqrt z + β / T ^ 3)) := by
  have hTPos : 0 < T := by linarith
  have hOneLeT : 1 ≤ T := by linarith
  have hFactorNonneg : 0 ≤ supportedSet := by linarith
  have hFactorSqLeT : supportedSet ^ 2 ≤ T := (pow_le_pow_right₀ hExpNonneg3 (by norm_num : 2 ≤ 10)).trans hCPowLe
  have hFactorLeT : supportedSet ≤ T := by
    have : supportedSet ≤ supportedSet ^ 2 := by nlinarith
    linarith
  have hnN : 1 ≤ hNKappaNonneg * N := by nlinarith
  have hProductNNonneg : 0 ≤ hNKappaNonneg * N := by linarith
  have hOneLeSqrtProductN : 1 ≤ Real.sqrt (hNKappaNonneg * N) := by
    have := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_one] at this
  have hSqrtProductNSq : Real.sqrt (hNKappaNonneg * N) ^ 2 = hNKappaNonneg * N := Real.sq_sqrt hProductNNonneg
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have hSqrtZLeT : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq hTPos.le
  have hsq : Real.sqrt (hNKappaNonneg * N * z) = Real.sqrt (hNKappaNonneg * N) * Real.sqrt z := Real.sqrt_mul hProductNNonneg z
  rw [hsq] at hSlotLe3
  rw [one_div]
  have hTPowFourLePowK : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ hOneLeT hk
  have hOneLeTPowK : 1 ≤ T ^ k := one_le_pow₀ hOneLeT
  have hTPowTwentyLePowKFive : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) hTPowFourLePowK 5
  have hPowFiveLe : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ hOneLeTPowK (by norm_num)
  have hInvPowKFiveLeInvPowTwenty : ((T ^ k) ^ 5)⁻¹ ≤ (T ^ 20)⁻¹ := inv_anti₀ (by positivity) hTPowTwentyLePowKFive
  have hInvPowTwentyLeInvPowFive : ((T ^ k) ^ 20)⁻¹ ≤ ((T ^ k) ^ 5)⁻¹ := inv_anti₀ (by positivity) hPowFiveLe
  have hu1 : T ^ 20 * (T ^ 20)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < (T ^ 20)⁻¹ := by positivity
  have hF0 : 0 ≤ ((T ^ k) ^ 5)⁻¹ := by positivity
  have hInvPowTwentyNonneg : 0 ≤ ((T ^ k) ^ 20)⁻¹ := by positivity
  set a := Real.sqrt (hNKappaNonneg * N) with hAEq6
  set s := Real.sqrt z with hsDef2
  set u := (T ^ 20)⁻¹ with huDef
  set F := ((T ^ k) ^ 5)⁻¹ with hFDef3
  set δ := ((T ^ k) ^ 20)⁻¹ with hDelta2
  have ha0 : 0 ≤ a := by linarith
  have hTPowFourteenLower : (430 : ℝ) ≤ T ^ 14 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 14
    norm_num at this
    linarith
  have key : 430 * T ^ 6 * u ≤ 1 := by
    have hTPowSixNonneg : 0 ≤ T ^ 6 := by positivity
    have : 430 * T ^ 6 ≤ T ^ 20 := by
      calc 430 * T ^ 6 ≤ T ^ 14 * T ^ 6 := mul_le_mul_of_nonneg_right hTPowFourteenLower hTPowSixNonneg
        _ = T ^ 20 := by ring
    calc 430 * T ^ 6 * u ≤ T ^ 20 * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := hu1
  have hX : 340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F ≤ 430 * T * u := by
    have e1 : supportedSet * δ ≤ T * u := mul_le_mul hFactorLeT (hInvPowTwentyLeInvPowFive.trans hInvPowKFiveLeInvPowTwenty) hInvPowTwentyNonneg hTPos.le
    have e2 : supportedSet ^ 2 * u ≤ T * u := mul_le_mul_of_nonneg_right hFactorSqLeT hu0.le
    have hFactorFLeTu : supportedSet * F ≤ T * u := mul_le_mul hFactorLeT hInvPowKFiveLeInvPowTwenty hF0 hTPos.le
    linarith
  have hErrorSumNonneg : 0 ≤ 340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F := by
    have := mul_nonneg hFactorNonneg hInvPowTwentyNonneg
    have := mul_nonneg (sq_nonneg supportedSet) hu0.le
    have := mul_nonneg hFactorNonneg hF0
    linarith
  have hErrorMulTPowLeOne : (340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * T ^ 5 ≤ 1 := by
    calc (340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * T ^ 5 ≤ 430 * T * u * T ^ 5 :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 430 * T ^ 6 * u := by ring
      _ ≤ 1 := key
  have hErrSmall : (340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * T ^ 2 * T ^ 3
        = (340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * T ^ 5 := by ring
      _ ≤ 1 := hErrorMulTPowLeOne
  have hErrorSumLe : 30 * δ + 80 * supportedSet ^ 2 * u * a + 310 * supportedSet * δ + 10 * supportedSet * E₀ ≤
      (340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * a := by
    have r1 := mul_nonneg hInvPowTwentyNonneg (sub_nonneg.2 hExpNonneg3)
    have r2 := mul_nonneg (mul_nonneg hFactorNonneg hInvPowTwentyNonneg) (sub_nonneg.2 hOneLeSqrtProductN)
    have hFactorEZeroLe : supportedSet * E₀ ≤ supportedSet * (F * a) := mul_le_mul_of_nonneg_left hDistLeE2 hFactorNonneg
    nlinarith
  have hUniformMassBound : ∀ p ∈ S, ∀ m : ℝ, 0 ≤ m → m ≤ mass3 p → m ≤ β * T →
      (30 * δ + 10 * supportedSet * (2 * (4 * supportedSet * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s)) ≤
        N * (hNKappaNonneg * (80 * supportedSet ^ 2 * ε * mass3 p * s + β / T ^ 3)) := by
    intro p hp m hm0 hm1 hmLeBetaT
    have hmas : 0 ≤ m * (a * s) := mul_nonneg hm0 (mul_nonneg ha0 hs0)
    have hc0 : 0 ≤ 80 * supportedSet ^ 2 * ε * (hNKappaNonneg * N) * s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) hProductNNonneg) hs0
    have hEpsTermLe : 80 * supportedSet ^ 2 * ε * a * (m * (a * s)) ≤ N * hNKappaNonneg * (80 * supportedSet ^ 2 * ε * mass3 p * s) := by
      calc 80 * supportedSet ^ 2 * ε * a * (m * (a * s)) = (80 * supportedSet ^ 2 * ε * (hNKappaNonneg * N) * s) * m := by
            rw [← hSqrtProductNSq]; ring
        _ ≤ (80 * supportedSet ^ 2 * ε * (hNKappaNonneg * N) * s) * mass3 p := mul_le_mul_of_nonneg_left hm1 hc0
        _ = N * hNKappaNonneg * (80 * supportedSet ^ 2 * ε * mass3 p * s) := by ring
    have hBetaTNonneg : 0 ≤ β * T := mul_nonneg hβ hTPos.le
    have hErrorMulMassLe : (30 * δ + 80 * supportedSet ^ 2 * u * a + 310 * supportedSet * δ + 10 * supportedSet * E₀) * (m * (a * s)) ≤
        N * hNKappaNonneg * (β / T ^ 3) := by
      calc (30 * δ + 80 * supportedSet ^ 2 * u * a + 310 * supportedSet * δ + 10 * supportedSet * E₀) * (m * (a * s))
          ≤ ((340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * a) * (m * (a * s)) :=
            mul_le_mul_of_nonneg_right hErrorSumLe hmas
        _ = (340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * (hNKappaNonneg * N) * (m * s) := by
            rw [← hSqrtProductNSq]; ring
        _ ≤ (340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * (hNKappaNonneg * N) * ((β * T) * T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hmLeBetaT hSqrtZLeT hs0 hBetaTNonneg) (mul_nonneg hErrorSumNonneg hProductNNonneg)
        _ = (hNKappaNonneg * N * β) * ((340 * supportedSet * δ + 80 * supportedSet ^ 2 * u + 10 * supportedSet * F) * T ^ 2) := by ring
        _ ≤ (hNKappaNonneg * N * β) * (1 / T ^ 3) :=
            mul_le_mul_of_nonneg_left hErrSmall (mul_nonneg hProductNNonneg hβ)
        _ = N * hNKappaNonneg * (β / T ^ 3) := by ring
    calc (30 * δ + 10 * supportedSet * (2 * (4 * supportedSet * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s))
        = 80 * supportedSet ^ 2 * ε * a * (m * (a * s)) +
          (30 * δ + 80 * supportedSet ^ 2 * u * a + 310 * supportedSet * δ + 10 * supportedSet * E₀) * (m * (a * s)) := by ring
      _ ≤ N * hNKappaNonneg * (80 * supportedSet ^ 2 * ε * mass3 p * s) + N * hNKappaNonneg * (β / T ^ 3) := add_le_add hEpsTermLe hErrorMulMassLe
      _ = N * (hNKappaNonneg * (80 * supportedSet ^ 2 * ε * mass3 p * s + β / T ^ 3)) := by ring
  have hTotalErrorNonneg : 0 ≤ 30 * δ + 10 * supportedSet * (2 * (4 * supportedSet * (ε + u) * a) + 30 * δ + E₀ + δ) := by
    have h1 := mul_nonneg (mul_nonneg hFactorNonneg (add_nonneg hε hu0.le)) ha0
    have h2 : 0 ≤ 2 * (4 * supportedSet * (ε + u) * a) + 30 * δ + E₀ + δ := by nlinarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hFactorNonneg) h2
    linarith
  calc 30 * δ * slotDegree + 10 * supportedSet * (2 * (4 * supportedSet * (ε + u) * a) + 30 * δ + E₀ + δ) * slotDegree
      = (30 * δ + 10 * supportedSet * (2 * (4 * supportedSet * (ε + u) * a) + 30 * δ + E₀ + δ)) * slotDegree := by ring
    _ ≤ (30 * δ + 10 * supportedSet * (2 * (4 * supportedSet * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          ∑ p ∈ S, wt p * (min (mass3 p) (β * T) * (a * s)) := mul_le_mul_of_nonneg_left hSlotLe3 hTotalErrorNonneg
    _ = ∑ p ∈ S, wt p * ((30 * δ + 10 * supportedSet * (2 * (4 * supportedSet * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          (min (mass3 p) (β * T) * (a * s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ ∑ p ∈ S, wt p * (N * (hNKappaNonneg * (80 * supportedSet ^ 2 * ε * mass3 p * s + β / T ^ 3))) := by
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p hp))
        exact hUniformMassBound p hp _ (le_min (hWeightNonneg12 p hp) (mul_nonneg hβ hTPos.le)) (min_le_left _ _)
          (min_le_right _ _)
    _ = N * ∑ p ∈ S, wt p * (hNKappaNonneg * (80 * supportedSet ^ 2 * ε * mass3 p * s + β / T ^ 3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

end ZeroEstimates.Field.Quantitative2.WeightedMassTransfer
