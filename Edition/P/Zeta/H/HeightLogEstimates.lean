/- Reading edition
Bounds inverse square roots of the level quantities, bounds a level index by a
logarithmic ratio, bounds log(2q₀³) linearly in log x, and combines several parameter
inequalities into product estimates. Warning: in the first product estimate,
upperScaleNN states 0 ≤ iN, not an upper bound. In the second, hDerivNe4 states
0 ≤ fiberCard. It involves no derivative and no disequality.
-/

module

public import P.Zeta.I.IndexedProfilePairingBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverAssembly.HeightLogEstimates

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inv_sqrt_product_bounds {x a η ℓ : ℝ} {N₁ m₁ : ℕ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hN : x ^ (2 * (a + 30)) ≤ N₁)
    (hm : (m₁ : ℝ) ≤ ℓ * x ^ (a + 30) + 1) (hℓ : 1 ≤ ℓ) (hProductEqEll : (N₁ : ℝ) * m₁ * η = ℓ) :
    (Real.sqrt N₁)⁻¹ * (Real.sqrt (N₁ * η))⁻¹ ≤ Real.sqrt 2 * x ^ (-(a + 30) / 2) ∧ (Real.sqrt N₁)⁻¹ ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  set u := x ^ (a + 30) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hN' : u ^ 2 ≤ N₁ := by
    have h2 : x ^ (2 * (a + 30)) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      ring_nf
    rwa [h2] at hN
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans (by nlinarith) hN'
  have hm0 : (0 : ℝ) < m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h | h
    · rw [h] at hProductEqEll
      simp at hProductEqEll
      linarith
    · exact_mod_cast h
  have hInvLe : 1 / (2 * u) ≤ N₁ * η := by
    have h1 : (N₁ : ℝ) * η = ℓ / m₁ := by
      rw [eq_div_iff hm0.ne']
      linarith [hProductEqEll]
    rw [h1, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have hHalfULe : u / 2 ≤ N₁ * (N₁ * η) := by
    have h3 : (N₁ : ℝ) * (1 / (2 * u)) ≤ N₁ * (N₁ * η) := mul_le_mul_of_nonneg_left hInvLe (by linarith)
    have h2 : u / 2 ≤ N₁ * (1 / (2 * u)) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hNEtaNonneg : 0 ≤ (N₁ : ℝ) * η := le_trans (by positivity) hInvLe
  refine ⟨?_, ?_⟩
  · rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
    have hs : x ^ (-(a + 30) / 2) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_mul hx0, ← Real.rpow_neg hx0]
      ring_nf
    rw [hs]
    have h4 : (Real.sqrt (N₁ * (N₁ * η)))⁻¹ ≤ (Real.sqrt (u / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hHalfULe)
    have h5 : (Real.sqrt (u / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_div' u (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]
    linarith
  · rw [inv_le_one₀ (Real.sqrt_pos.2 (by linarith))]
    exact Real.one_le_sqrt.2 hN1

theorem index_succ_le_log_ratio (E : ZeroDensityData2 L) {a₀ q₀ : ℝ} (hβ : E.g.β = a₀ / q₀ ^ 3) (ha₀ : 0 < a₀) (hq₀ : 0 < q₀)
    {j : ℕ} (h : E.bandScale (j + 1) ≤ 2 * a₀) :
    (j : ℝ) + 1 ≤ Real.log (2 * q₀ ^ 3) / (E.N₁ * E.g.η) := by
  have hN : (0 : ℝ) < E.N₁ * E.g.η := mul_pos (by have := E.hFiberCondition; positivity) E.g.etaPos
  rw [le_div_iff₀ hN]
  unfold ZeroDensityData2.bandScale at h
  rw [hβ] at h
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have he : Real.exp (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η) ≤ 2 * q₀ ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq3] at h
    nlinarith [Real.exp_pos (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η)]
  have := (Real.le_log_iff_exp_le (by positivity)).2 he
  push_cast at this
  linarith

theorem log_two_mul_cube_le {x e q₀ : ℝ} (hx : 1 ≤ x) (hOneLeQZero : 1 ≤ q₀) (hq : q₀ ≤ 2 * x ^ e) :
    Real.log (2 * q₀ ^ 3) ≤ 3 + 3 * e * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log q₀ ≤ Real.log 2 + e * Real.log x := by
    have := Real.log_le_log (by linarith) hq
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 e).ne', Real.log_rpow hx0] at this
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  push_cast
  nlinarith

theorem scaled_product_le_of_factor_bounds {iN cN Sf Pm d J sF L₀ Λ F X s auxFactor auxBound4 scaledWeightPerPrime ratioBound2 B : ℝ} (upperScaleNN : 0 ≤ iN) (hCNPos : 0 < cN)
    (hSfLe : Sf ≤ d * J * sF) (hIndexJ : J = L₀ / (cN * cN)) (hQ : iN * cN⁻¹ ≤ ratioBound2) (hd : 0 ≤ d) (hLZeroAux : 0 ≤ L₀)
    (hLZeroLeLambda : L₀ ≤ Λ) (hNonzeroAux2 : 0 ≤ sF) (hsF : sF ≤ F) (hF : F ≤ X) (hPmFactor : Pm = F * s * auxFactor) (hs0 : 0 ≤ s)
    (hs : s ≤ scaledWeightPerPrime) (hAuxNonneg : 0 ≤ auxFactor) (hAuxLe : auxFactor ≤ auxBound4) (hfin : X ^ 2 * auxBound4 * d * Λ * ratioBound2 ≤ B) :
    iN * (Sf * (cN * Pm)) ≤ scaledWeightPerPrime * B := by
  have hF0 : 0 ≤ F := hNonzeroAux2.trans hsF
  have hXNonneg : 0 ≤ X := hF0.trans hF
  have hScaledWeightNonneg : 0 ≤ scaledWeightPerPrime := hs0.trans hs
  have hConstNonneg2 : 0 ≤ auxBound4 := hAuxNonneg.trans hAuxLe
  have hRatioBoundNonneg : 0 ≤ ratioBound2 := le_trans (mul_nonneg upperScaleNN (inv_nonneg.2 hCNPos.le)) hQ
  have hP0 : 0 ≤ Pm := by rw [hPmFactor]; exact mul_nonneg (mul_nonneg hF0 hs0) hAuxNonneg
  have h1 : iN * (Sf * (cN * Pm)) ≤ iN * (d * J * sF * (cN * Pm)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSfLe (mul_nonneg hCNPos.le hP0)) upperScaleNN
  have h2 : iN * (d * J * sF * (cN * Pm)) = (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := by
    rw [hIndexJ]
    field_simp
  have h3 : sF * Pm ≤ X ^ 2 * scaledWeightPerPrime * auxBound4 := by
    rw [hPmFactor]
    have h4 : F * s * auxFactor ≤ F * scaledWeightPerPrime * auxBound4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hF0) hAuxLe hAuxNonneg (mul_nonneg hF0 hScaledWeightNonneg)
    have h5 : sF * (F * s * auxFactor) ≤ F * (F * scaledWeightPerPrime * auxBound4) :=
      mul_le_mul hsF h4 (mul_nonneg (mul_nonneg hF0 hs0) hAuxNonneg) hF0
    have hFMulLe : F * (F * scaledWeightPerPrime * auxBound4) ≤ X * (X * scaledWeightPerPrime * auxBound4) :=
      mul_le_mul hF (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hScaledWeightNonneg) hConstNonneg2)
        (mul_nonneg (mul_nonneg hF0 hScaledWeightNonneg) hConstNonneg2) hXNonneg
    nlinarith
  have h7 : (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) ≤ ratioBound2 * (d * Λ * (X ^ 2 * scaledWeightPerPrime * auxBound4)) :=
    mul_le_mul hQ (mul_le_mul (mul_le_mul_of_nonneg_left hLZeroLeLambda hd) h3 (mul_nonneg hNonzeroAux2 hP0)
      (mul_nonneg hd (hLZeroAux.trans hLZeroLeLambda))) (mul_nonneg (mul_nonneg hd hLZeroAux) (mul_nonneg hNonzeroAux2 hP0)) hRatioBoundNonneg
  have hReassoc : ratioBound2 * (d * Λ * (X ^ 2 * scaledWeightPerPrime * auxBound4)) = scaledWeightPerPrime * (X ^ 2 * auxBound4 * d * Λ * ratioBound2) := by ring
  calc iN * (Sf * (cN * Pm)) ≤ (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := h1.trans h2.le
    _ ≤ scaledWeightPerPrime * (X ^ 2 * auxBound4 * d * Λ * ratioBound2) := h7.trans hReassoc.le
    _ ≤ scaledWeightPerPrime * B := mul_le_mul_of_nonneg_left hfin hScaledWeightNonneg

theorem scaled_product_le {iN fiberCard d indexFactor T Z y Pm F X s auxFactor auxBound4 scaledWeightPerPrime B : ℝ} (hInvSqrtNonneg : 0 ≤ iN) (upperScaleNN : iN ≤ 1) (hDerivNe4 : 0 ≤ fiberCard)
    (hFiberCardLeZ : fiberCard ≤ Z) (hd : 0 ≤ d) (hENonneg2 : 0 ≤ indexFactor) (hIndexLeZ : indexFactor ≤ Z) (hOneLeZ : 1 ≤ Z) (hT : Z ^ 3 ≤ T) (hy : Z⁻¹ ≤ y)
    (hPmFactor : Pm = F * s * auxFactor) (hF0 : 0 ≤ F) (hF : F ≤ X) (hs0 : 0 ≤ s) (hs : s ≤ scaledWeightPerPrime) (hAuxNonneg : 0 ≤ auxFactor)
    (hAuxLe : auxFactor ≤ auxBound4) (hfin : X * auxBound4 * d * y ≤ B) :
    iN * (fiberCard * (d * (indexFactor * (T⁻¹ * Pm)))) ≤ scaledWeightPerPrime * B := by
  have hZPos : 0 < Z := by linarith
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hScaledWeightNonneg : 0 ≤ scaledWeightPerPrime := hs0.trans hs
  have hConstNonneg2 : 0 ≤ auxBound4 := hAuxNonneg.trans hAuxLe
  have hP0 : 0 ≤ Pm := by rw [hPmFactor]; exact mul_nonneg (mul_nonneg hF0 hs0) hAuxNonneg
  have hPmFactor : Pm ≤ X * scaledWeightPerPrime * auxBound4 := by
    rw [hPmFactor]
    exact mul_le_mul (mul_le_mul hF hs hs0 (hF0.trans hF)) hAuxLe hAuxNonneg (mul_nonneg (hF0.trans hF) hScaledWeightNonneg)
  have hZT : Z * Z * T⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hTPos, inv_mul_eq_div, le_div_iff₀ hZPos]
    nlinarith
  have hy0 : 0 ≤ y := le_trans (inv_nonneg.2 hZPos.le) hy
  have hTInvNonneg : 0 ≤ T⁻¹ := inv_nonneg.2 hTPos.le
  have h1 : iN * (fiberCard * (d * (indexFactor * (T⁻¹ * Pm)))) ≤ 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) :=
    mul_le_mul upperScaleNN (mul_le_mul hFiberCardLeZ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hIndexLeZ
      (mul_nonneg hTInvNonneg hP0)) hd) (mul_nonneg hd (mul_nonneg hENonneg2 (mul_nonneg hTInvNonneg hP0))) hZPos.le)
      (mul_nonneg hDerivNe4 (mul_nonneg hd (mul_nonneg hENonneg2 (mul_nonneg hTInvNonneg hP0)))) zero_le_one
  have h2 : 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) = (Z * Z * T⁻¹) * (d * Pm) := by ring
  have h3 : (Z * Z * T⁻¹) * (d * Pm) ≤ y * (d * (X * scaledWeightPerPrime * auxBound4)) :=
    mul_le_mul (hZT.trans hy) (mul_le_mul_of_nonneg_left hPmFactor hd) (mul_nonneg hd hP0) hy0
  have h4 : y * (d * (X * scaledWeightPerPrime * auxBound4)) = scaledWeightPerPrime * (X * auxBound4 * d * y) := by ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ scaledWeightPerPrime * B := mul_le_mul_of_nonneg_left hfin hScaledWeightNonneg

end ZetaTheory.LocalCoverAssembly.HeightLogEstimates

end
