/- Reading edition
Bounds the finite sum over R bins of the rational and exponentially decaying error terms
by an explicit closed-form expression in c1, ε, T, C1, and δ.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import P.Zeta.T.TelescopingRiemannSumBounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ZetaTheory.TargetApprox

set_option maxHeartbeats 800000 in
theorem sum_binError_terms_le {R : ℕ} {Δ ε T c1 C1 δ : ℝ} (hDeltaPos9 : 0 < Δ) (hDeltaLe15 : Δ ≤ 1 / 4) (hε0 : 0 < ε)
    (hEightEps : ε < 1 / 8) (hu0 : 1 ≤ 2 * ε * T) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hRT : (R : ℝ) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, 730 * Δ ^ 2 / c1 ^ 2 *
        ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
          ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1) ≤
      6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
        δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  have hT : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith
  have hRSubOneMulDeltaLeT : ((R : ℝ) - 1) * Δ ≤ T := by
    have : ((R : ℝ) - 1) * Δ = R * Δ - Δ := by ring
    linarith
  have hCancelT : T / (2 * ε * T) = 1 / (2 * ε) := by
    field_simp
  have hTwoEpsTLeQuarterT : 2 * ε * T ≤ T / 4 := by
    have := mul_lt_mul_of_pos_right hEightEps hT
    linarith
  have hUZeroEstimate := sum_mul_reciprocal_decay_le (u0 := 2 * ε * T) (by linarith) hDeltaPos9 hT.le hRSubOneMulDeltaLeT
  have hsq := sum_inv_sq_step_le (u0 := 2 * ε * T) (by linarith) hDeltaPos9 R
  have hREstimate := sum_mul_exp_neg_half_le hDeltaPos9 R
  rw [logScaleBound, hCancelT] at hUZeroEstimate
  set u0 := 2 * ε * T with huDef2
  set M := 1 + 1 / (2 * ε) with hMDef
  set l := Real.log M with hlDef
  set A := |C1| with hADef
  set L := Real.log (2 / ε) with hLDef
  set p := Real.exp (-(ε * T)) with hpDef
  clear_value u0 M l A L p
  have hUZeroPos : 0 < u0 := by linarith
  have hA : 0 ≤ A := by
    rw [hADef]
    exact abs_nonneg _
  have hinv : 4 < 1 / (2 * ε) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hFiveLtM : 5 < M := by
    rw [hMDef]
    linarith
  have hMPos : 0 < M := by linarith
  have hOneLeL : 1 ≤ l := by
    have : Real.exp 1 ≤ M := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) this
      _ = l := hlDef.symm
  have hL2 : L ≤ 2 * l := by
    have h1 : 2 / ε ≤ M ^ 2 := by
      have : 2 / ε = 4 * (1 / (2 * ε)) := by
        field_simp
        norm_num
      rw [this, hMDef]
      nlinarith [sq_nonneg (1 / (2 * ε) - 1)]
    calc L = Real.log (2 / ε) := hLDef
      _ ≤ Real.log (M ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * l := by
        rw [Real.log_pow, hlDef]
        push_cast
        ring
  have hLNonneg : 0 ≤ L := by
    rw [hLDef]
    exact Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hEpsLLeTwo : ε * L ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / ε by positivity)
    have h2 : ε * (2 / ε) = 2 := by field_simp
    rw [← hLDef] at h1
    nlinarith
  have hTLeUZeroMulM : T ≤ u0 * M := by
    have : u0 * M = 2 * ε * T + T := by
      rw [huDef2, hMDef]
      field_simp
    rw [this]
    nlinarith
  have hp1 : p ≤ 1 := by
    rw [hpDef]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hp0 : 0 < p := by
    rw [hpDef]
    exact Real.exp_pos _
  have hxp : ε * T * p ≤ 1 := by
    have h1 := Real.add_one_le_exp (ε * T)
    have h2 : Real.exp (ε * T) * p = 1 := by
      rw [hpDef, ← Real.exp_add]
      simp
    nlinarith
  have hDeltaLeOne4 : Δ ≤ 1 := by linarith
  have hSummandBound : ∀ r ∈ Finset.range R,
      730 * Δ ^ 2 / c1 ^ 2 * ((u0 / (u0 + r * Δ)) ^ 2 + ε * p * Real.exp (-((r : ℝ) * Δ / 2))) *
        (A * ((u0 + r * Δ) / 2 + L) + δ * T + 1) ≤
      730 / c1 ^ 2 * (A * u0 / 2 * (Δ * (u0 / (u0 + r * Δ))) +
        (A * L + δ * T + 1) * (Δ * (u0 / (u0 + r * Δ)) ^ 2) +
        (3 * A + δ + 1) * (Δ * Real.exp (-((r : ℝ) * Δ / 2)))) := by
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hr
    have hRDeltaAddDeltaLeT : (r : ℝ) * Δ + Δ ≤ T := by
      have := mul_le_mul_of_nonneg_right hr' hDeltaPos9.le
      have h2 : ((r : ℝ) + 1) * Δ = r * Δ + Δ := by ring
      linarith
    have hRDeltaNonneg : 0 ≤ (r : ℝ) * Δ := by positivity
    set x := (r : ℝ) * Δ with hxDef
    set b := u0 / (u0 + x) with hbDef
    set q := Real.exp (-(x / 2)) with hqDef2
    have hBNonneg : 0 ≤ b := by positivity
    have hQNonneg : 0 ≤ q := (Real.exp_pos _).le
    have hbx : b ^ 2 * (u0 + x) = u0 * b := by
      have : u0 + x ≠ 0 := by positivity
      rw [hbDef]
      field_simp
    clear_value x b q
    have hK0 : 0 ≤ A * ((u0 + x) / 2 + L) + δ * T + 1 := by
      have := mul_nonneg hA (show 0 ≤ (u0 + x) / 2 + L by linarith)
      have := mul_nonneg hδ hT.le
      linarith
    have hEpsPMulLe : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1) ≤ 3 * A + δ + 1 := by
      have h1 : (u0 + x) / 2 ≤ T := by linarith
      have hεp : 0 ≤ ε * p := mul_nonneg hε0.le hp0.le
      have h2 : ε * p * ((u0 + x) / 2) ≤ 1 := by
        calc ε * p * ((u0 + x) / 2) ≤ ε * p * T := mul_le_mul_of_nonneg_left h1 hεp
          _ = ε * T * p := by ring
          _ ≤ 1 := hxp
      have h3 : ε * p * L ≤ 2 := by
        have : 0 ≤ ε * L := mul_nonneg hε0.le hLNonneg
        calc ε * p * L = p * (ε * L) := by ring
          _ ≤ 1 * (ε * L) := mul_le_mul_of_nonneg_right hp1 this
          _ ≤ 2 := by linarith
      have h4 : ε * p * (δ * T) ≤ δ := by
        calc ε * p * (δ * T) = δ * (ε * T * p) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hxp hδ
          _ = δ := by ring
      have h5 : ε * p ≤ 1 := by
        calc ε * p ≤ ε * 1 := mul_le_mul_of_nonneg_left hp1 hε0.le
          _ ≤ 1 := by linarith
      have hAMulSecondLe := mul_le_mul_of_nonneg_left h2 hA
      have h7 := mul_le_mul_of_nonneg_left h3 hA
      have : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)
          = A * (ε * p * ((u0 + x) / 2)) + A * (ε * p * L) + ε * p * (δ * T) + ε * p := by ring
      rw [this]
      linarith
    have hProductNonneg : 0 ≤ (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1) :=
      mul_nonneg (by positivity) hK0
    have key : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
        A * u0 / 2 * (Δ * b) + (A * L + δ * T + 1) * (Δ * b ^ 2) + (3 * A + δ + 1) * (Δ * q) := by
      have h0 := mul_le_mul_of_nonneg_right hDeltaLeOne4 (mul_nonneg hDeltaPos9.le hProductNonneg)
      have h1 : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
          Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by
        calc Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))
            = Δ * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by ring
          _ ≤ 1 * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := h0
          _ = _ := one_mul _
      have h2 : Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) =
          A * Δ / 2 * (b ^ 2 * (u0 + x)) + (A * L + δ * T + 1) * (Δ * b ^ 2) +
            Δ * q * (ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by ring
      have h3 := mul_le_mul_of_nonneg_left hEpsPMulLe (show 0 ≤ Δ * q by positivity)
      rw [hbx] at h2
      have h4 : A * Δ / 2 * (u0 * b) = A * u0 / 2 * (Δ * b) := by ring
      have h5 : Δ * q * (3 * A + δ + 1) = (3 * A + δ + 1) * (Δ * q) := by ring
      linarith
    calc 730 * Δ ^ 2 / c1 ^ 2 * (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)
        = 730 / c1 ^ 2 * (Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
  have hsum := Finset.sum_le_sum hSummandBound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  refine hsum.trans ?_
  have hc : 0 ≤ 730 / c1 ^ 2 := by positivity
  rw [show 6570 / c1 ^ 2 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0) =
    730 / c1 ^ 2 * (9 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc
  have hALAddDeltaTNonneg : 0 ≤ A * L + δ * T + 1 := by
    have := mul_nonneg hA hLNonneg
    have := mul_nonneg hδ hT.le
    linarith
  have hc3 : 0 ≤ 3 * A + δ + 1 := by linarith
  have t1 := mul_le_mul_of_nonneg_left hUZeroEstimate (show 0 ≤ A * u0 / 2 by positivity)
  have t2 := mul_le_mul_of_nonneg_left hsq hALAddDeltaTNonneg
  have hScaledSumLe := mul_le_mul_of_nonneg_left hREstimate hc3
  rw [Finset.mul_sum] at t1 t2 hScaledSumLe
  refine le_trans (add_le_add (add_le_add t1 t2) hScaledSumLe) ?_
  have hlNonneg : 0 ≤ l := by linarith
  have hul : u0 ≤ u0 * l := le_mul_of_one_le_right hUZeroPos.le hOneLeL
  have hs1 : Δ + u0 * l ≤ 5 / 4 * (u0 * l) := by linarith
  have u1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ A * u0 / 2 by positivity)
  have hALLeTwoAl : A * L ≤ A * (2 * l) := mul_le_mul_of_nonneg_left hL2 hA
  have hDeltaTLeDeltaUZeroM : δ * T ≤ δ * (u0 * M) := mul_le_mul_of_nonneg_left hTLeUZeroMulM hδ
  have hDeltaAddUZeroLe : Δ + u0 ≤ 5 / 4 * u0 := by linarith
  have hUpperFactorNonneg : 0 ≤ A * (2 * l) + δ * (u0 * M) + 1 := by
    have := mul_nonneg hA (show 0 ≤ 2 * l by linarith)
    have := mul_nonneg hδ (mul_nonneg hUZeroPos.le hMPos.le)
    linarith
  have hFirstProductLe : (A * L + δ * T + 1) * (Δ + u0) ≤ (A * (2 * l) + δ * (u0 * M) + 1) * (5 / 4 * u0) :=
    mul_le_mul (by linarith) hDeltaAddUZeroLe (by linarith) hUpperFactorNonneg
  have hSecondProductLe : (3 * A + δ + 1) * (Δ + 2) ≤ (3 * A + δ + 1) * (9 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hc3
  have hu2 : u0 ≤ u0 ^ 2 := by
    calc u0 = u0 * 1 := (mul_one _).symm
      _ ≤ u0 * u0 := mul_le_mul_of_nonneg_left hu0 hUZeroPos.le
      _ = u0 ^ 2 := (sq u0).symm
  have hOneLeUZeroSq : 1 ≤ u0 ^ 2 := by linarith
  have f1 : A * l * u0 ≤ A * l * u0 ^ 2 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hA hlNonneg)
  have f2 : A ≤ A * u0 := le_mul_of_one_le_right hA hu0
  have hUZeroSqLe : u0 ^ 2 ≤ u0 ^ 2 * M := le_mul_of_one_le_right (by positivity) (by linarith)
  have hOneLeUZeroSqM : 1 ≤ u0 ^ 2 * M := by linarith
  have hDeltaLeDeltaUZeroSqM : δ ≤ δ * (u0 ^ 2 * M) := le_mul_of_one_le_right hδ hOneLeUZeroSqM
  have hAlUZeroSqNonneg : 0 ≤ A * l * u0 ^ 2 := by positivity
  have hDeltaUZeroSqMNonneg : 0 ≤ δ * (u0 ^ 2 * M) := by positivity
  have hAUZeroNonneg : 0 ≤ A * u0 := by positivity
  linarith

end ZetaTheory.TargetApprox
