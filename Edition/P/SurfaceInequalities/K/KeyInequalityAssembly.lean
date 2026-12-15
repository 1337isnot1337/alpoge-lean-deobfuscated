/- Reading edition
Combines special linear and growth hypotheses with a key inequality and scale condition to
derive a bound for a chain of divisors.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem key_inequality_assembly : LineNegativityReduction := by
  intro hSL hGrowth L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hKeyIneq hScaleCond l P hl hE hfP
  have := hx.closed
  by_contra hn
  push Not at hn
  set H0 := finsetDivisor K ({1, x} : Finset K) with hH0
  set fiberSum := eval2 K t + H0 with hENonneg
  obtain ⟨w, hwl, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l) (by rintro rfl; simp at hl)
  have hLineEq : l = K ∙ w := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hwl) (by rw [finrank_span_singleton hw0, hl])).symm
  obtain ⟨M, hM⟩ := (hSL L Ω K t x ht hx W G ⊥ w).1 hKeyIneq.span (by simpa using hw0)
  have hst := (hKeyIneq.step ⊥ w M hM).1
  rw [bot_sup_eq, hKeyIneq.bot.1, sub_zero, ← hLineEq] at hst
  set a := B P P
  set b := B P fiberSum
  set cc := B fiberSum fiberSum
  set β := B (eval2 K t) fiberSum
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * |b| + |cc|) / a + |β| / B (eval2 K t) P + 1)
  have hRatioNonneg : 0 ≤ (2 * |b| + |cc|) / a := div_nonneg (by positivity) hn.le
  have hBetaRatioNonneg : 0 ≤ |β| / B (eval2 K t) P := div_nonneg (abs_nonneg _) hfP.le
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hLtMA : 2 * |b| + |cc| < m * a := by
    have : (2 * |b| + |cc|) / a < m := by linarith
    rwa [div_lt_iff₀ hn] at this
  have hmf : |β| < m * B (eval2 K t) P := by
    have : |β| / B (eval2 K t) P < m := by linarith
    rwa [div_lt_iff₀ hfP] at this
  have hm0 : (0 : ℝ) < m := by linarith
  have hmNeZero : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmN : 0 < m := by exact_mod_cast hm0
  set q : ℚ := 1 / (m : ℚ) with hq
  have hqr : (q : ℝ) = 1 / m := by rw [hq]; push_cast; ring
  have hBLinLeft : ∀ X, B X (P - q • fiberSum) = B X P - q * B X fiberSum := fun X => by
    simp only [map_sub, map_smul, Rat.smul_def]
  have hBLinRight : ∀ X, B (P - q • fiberSum) X = B P X - q * B fiberSum X := fun X => by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  have hBExpand : B (P - q • fiberSum) (P - q • fiberSum) = a - 2 * q * b + q ^ 2 * cc := by
    rw [hBLinRight, hBLinLeft, hBLinLeft, hB.symm fiberSum P]; ring
  have hfq : B (eval2 K t) (P - q • fiberSum) = B (eval2 K t) P - q * β := hBLinLeft _
  have hqmOne : (q : ℝ) * m = 1 := by rw [hqr]; field_simp
  have hqPos : (0 : ℝ) < q := by rw [hqr]; positivity
  have hBPos : 0 < B (P - q • fiberSum) (P - q • fiberSum) := by
    rw [hBExpand]
    have e1 : -(2 * q * b) ≥ -(2 * q * |b|) := by nlinarith [le_abs_self b]
    have e2 : (q : ℝ) ^ 2 * cc ≥ -(q * |cc|) := by
      have h3 : (q : ℝ) ≤ 1 := by nlinarith
      have h4 : (q : ℝ) ^ 2 * cc ≥ (q : ℝ) ^ 2 * (-|cc|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le cc) (by positivity)
      have h5 : (q : ℝ) ^ 2 * |cc| ≤ q * |cc| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg cc)
      linarith
    have hScaledLt : (q : ℝ) * (2 * |b| + |cc|) < 1 * a := by
      rw [← hqmOne]; nlinarith
    nlinarith
  have hFiberPos : 0 < B (eval2 K t) (P - q • fiberSum) := by
    rw [hfq]
    have : (q : ℝ) * |β| < 1 * B (eval2 K t) P := by rw [← hqmOne]; nlinarith
    nlinarith [le_abs_self β]
  have hP' := hGrowth L Ω K t x ht hx B hB _ hBPos hFiberPos
  have h1 : Vojta L Ω (c l - q • fiberSum) := by
    have := effective_add hE hP'
    rwa [show c l - P + (P - q • fiberSum) = c l - q • fiberSum by abel] at this
  have h2 : Vojta L Ω ((m : ℚ) • c l - fiberSum) := by
    have := effective_qsmul_of_nonneg (q := (m : ℚ)) (by positivity) h1
    rwa [smul_sub, smul_smul, hq, mul_one_div_cancel hmNeZero, one_smul] at this
  have hPairing : LinearlyEquivalent L Ω ((m : ℚ) • (M - D) - fiberSum) ((m : ℚ) • c l - fiberSum) := by
    obtain ⟨s0, hs0, h0⟩ := hst.symm
    exact LinearlyEquivalent.sub2 ⟨s0 ^ m, pow_ne_zero _ hs0, fun V hV => by rw [budget_nsmul, budget_nsmul, h0 V hV, mul_pow, map_pow]⟩
      LinearlyEquivalent.rfl
  obtain ⟨s, hs0, hsSpec⟩ := effective_iff_exists_valuation_le.mp (hPairing.of_equivalent h2)
  refine hScaleCond w hw0 m hmN s hs0 fun V hV => ?_
  obtain ⟨u, hu⟩ := exists_generalPosition D V
  have hu' := generalPosition_iff_valuation_eq.mp hu
  have hu0 := ne_zero_of_realizes hu
  obtain ⟨g, hg0, hg⟩ := exists_ne_zero_valuation_eq_budget M V
  obtain ⟨τ, hTauVal, hτ⟩ := exists_ne_zero_valuation_eq_budget (eval2 K t) V
  obtain ⟨ξ, hXiNeZero, hξ⟩ := exists_ne_zero_valuation_eq_budget H0 V
  have hTauValNe : V.valuation τ ≠ 0 := by simpa using hTauVal
  have hXiValNe : V.valuation ξ ≠ 0 := by simpa using hXiNeZero
  have hgValNe : V.valuation g ≠ 0 := by simpa using hg0
  have hvu : V.valuation u ≠ 0 := by simpa using hu0
  have hk : V.valuation (s * (u / g) ^ m) * (V.valuation τ * V.valuation ξ) ≤ 1 := by
    have hs := hsSpec V hV
    rw [budget_sub, budget_nsmul, budget_sub, hENonneg, divisorValue_add, ← hg, ← hu', ← hτ, ← hξ] at hs
    rw [map_mul, map_pow, map_div₀]
    calc V.valuation s * (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ)
        ≤ (V.valuation g / V.valuation u) ^ m / (V.valuation τ * V.valuation ξ) *
            (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ) :=
          mul_le_mul_left (mul_le_mul_left hs _) _
      _ = 1 := by
        rw [div_pow, div_pow]
        simp only [div_eq_mul_inv]
        rw [show V.valuation g ^ m * (V.valuation u ^ m)⁻¹ * (V.valuation τ * V.valuation ξ)⁻¹ *
            (V.valuation u ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation τ * V.valuation ξ) =
            (V.valuation g ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation u ^ m * (V.valuation u ^ m)⁻¹) *
            ((V.valuation τ * V.valuation ξ) * (V.valuation τ * V.valuation ξ)⁻¹) by ac_rfl]
        rw [mul_inv_cancel₀ (pow_ne_zero _ hgValNe), mul_inv_cancel₀ (pow_ne_zero _ hvu),
          mul_inv_cancel₀ (mul_ne_zero hTauValNe hXiValNe), one_mul, one_mul]
  have hτ1 : 1 ≤ V.valuation τ := by rw [hτ, divisorValue_genericFiber_eq_max]; exact le_max_left _ _
  have htValLe : V.valuation (algebraMap Ω K t) ≤ V.valuation τ := by rw [hτ, divisorValue_genericFiber_eq_max]; exact le_max_right _ _
  have hOneLeXi : 1 ≤ V.valuation ξ := by rw [hξ, hH0, budget_pair_eq_max]; exact le_max_left _ _
  have hxValLe : V.valuation x ≤ V.valuation ξ := by
    rw [hξ, hH0, budget_pair_eq_max]
    simpa using le_max_right (1 : V.ValueGroup) (V.valuation x)
  set y := s * (u / g) ^ m
  refine ⟨u / g, u, div_ne_zero hu0 hg0, hu, ?_, ?_, ?_, ?_⟩
  · rw [div_div_cancel₀ hu0, mem_localLattice_iff_closure_one]
    obtain ⟨z, hz, hz'⟩ := (hM.2 V hV g).mpr hg.le
    rw [Submodule.mem_bot] at hz
    simpa [hz] using hz'
  · rw [← V.valuation_le_one_iff]
    refine le_trans ?_ hk
    exact le_mul_of_one_le_right' (one_le_mul hτ1 hOneLeXi)
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (htValLe.trans (le_mul_of_one_le_right' hOneLeXi)) _
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (hxValLe.trans (le_mul_of_one_le_left' hτ1)) _

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
