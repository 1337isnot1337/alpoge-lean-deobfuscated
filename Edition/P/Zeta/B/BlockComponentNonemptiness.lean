/- Reading edition
Proves (x+2) C log x ≤ x² for large x and, assuming band approximants exist, shows a
certain block component structure is nonempty for each index and Galois element.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.E.ExponentialBandMembership
public import P.ZeroEstimates.S.ScalingParameterInequalitiesPart2
public import P.ZeroEstimates.A.ApproximantMonotonicity

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit.ComponentNonempty

theorem eventually_linear_log_le_sq (C : ℝ) (hC : 0 ≤ C) :
    ∃ x₂ : ℝ, 4 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x → (x + 2) * (C * Real.log x) ≤ x ^ 2 := by
  refine ⟨max 4 ((4 * C) ^ 2), le_max_left _ _, fun x hx => ?_⟩
  have hFourLeX : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hLogLeSqrt : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
    rw [Real.log_sqrt hx0] at h1
    linarith
  have hsC : 4 * C ≤ Real.sqrt x := by
    calc 4 * C = Real.sqrt ((4 * C) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
  calc (x + 2) * (C * Real.log x) ≤ (2 * x) * (C * (2 * Real.sqrt x)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hLogLeSqrt hC)
          (mul_nonneg hC (Real.log_nonneg (by linarith))) (by linarith)
    _ = 4 * C * Real.sqrt x * x := by ring
    _ ≤ Real.sqrt x * Real.sqrt x * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsC hs0) hx0
    _ = x ^ 2 := by rw [hss]; ring

theorem nonempty_block_component_structure (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (bi : Fin Support2.I × Fin R.componentInterval) (τ : L ≃ₐ[ℚ] L),
      Nonempty (haveI := Support2.qNeZero; Support2.w.RationalApproximantFamily R.sc'.ω τ Support2.q Support2.sc.n (indicatorProfile2 Support2.a₀ (R.S (.inr bi)) τ)
        (Support2.x ^ ((a + 12) * cH)) (Support2.h * Support2.x ^ (-(10 * a + 79))) (Support2.x ^ (-(20 * (a + 12)))) R.sc'.τ
        (Support2.x ^ (-(20 * (a + 12))))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := OutputSplit.ExponentialBands.exists_scale_grid_for_profiles (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 scale windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ bound5 scale windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hxTwoLower, hx₂⟩ := eventually_linear_log_le_sq (max B 0) (le_max_right _ _)
  refine ⟨max x₁ x₂, fun Support2 R hx bi τ => ?_⟩
  haveI := Support2.qNeZero
  obtain ⟨g, hgMem2, hgSpec6, hGProp, hgexp, hgClose⟩ := hx₁ Support2 R ((le_max_left _ _).trans hx) bi
  have ha₀ : Support2.a₀ = Support2.h * Support2.x := rfl
  rw [ha₀] at hgMem2 hgSpec6
  have hxx : x₂ ≤ Support2.x := (le_max_right _ _).trans hx
  have hFourLeX : 4 ≤ Support2.x := hxTwoLower.trans hxx
  have hx0 : 0 < Support2.x := by linarith
  have hx1 : 1 ≤ Support2.x := by linarith
  have ha := R.ha0_2
  have hS := Support2.hSieve2
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Support2.x ^ (a + 12) := ⟨_, rfl⟩
  have hXLeT : Support2.x ≤ T := by
    rw [hT]
    calc Support2.x = Support2.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Support2.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx12 : Support2.x ^ (12 : ℕ) ≤ T := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hOneLeT2 : 1 ≤ T := hx1.trans hXLeT
  have hHundredLeT : 100 ≤ T := by
    have : (100 : ℝ) ≤ Support2.x ^ (12 : ℕ) :=
      calc (100 : ℝ) ≤ 4 ^ 12 := by norm_num
        _ ≤ Support2.x ^ 12 := pow_le_pow_left₀ (by norm_num) hFourLeX 12
    linarith
  have hTwoXSqLe : 2 * Support2.x ^ 2 ≤ T := by
    have h : (2 : ℝ) ≤ Support2.x ^ 10 :=
      calc (2 : ℝ) ≤ 4 ^ 10 := by norm_num
        _ ≤ Support2.x ^ 10 := pow_le_pow_left₀ (by norm_num) hFourLeX 10
    have : 2 * Support2.x ^ 2 ≤ Support2.x ^ (12 : ℕ) :=
      calc 2 * Support2.x ^ 2 ≤ Support2.x ^ 10 * Support2.x ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = Support2.x ^ 12 := by ring
    linarith
  have hXPowEq : ∀ k : ℕ, Support2.x ^ ((a + 12) * (k : ℝ)) = T ^ k := fun k => by
    rw [hT, Real.rpow_mul hx0.le, Real.rpow_natCast]
  have hXNegPow : Support2.x ^ (-(20 * (a + 12))) = (T ^ 20)⁻¹ := by
    have e : (-(20 * (a + 12)) : ℝ) = -((a + 12) * ((20 : ℕ) : ℝ)) := by push_cast; ring
    rw [e, Real.rpow_neg hx0.le, hXPowEq]
  have hQZeroPos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hTPowMulLe : T ^ cH * Support2.x ^ (10 * (a + 8)) ≤ R.q₀ := by
    rw [← hXPowEq cH, ← Real.rpow_add hx0]
    exact R.hqZeroLower
  have hOneLeXPow : 1 ≤ Support2.x ^ (10 * (a + 8)) := Real.one_le_rpow hx1 (by linarith)
  have hOneLeTPow7 : 1 ≤ T ^ cH := one_le_pow₀ hOneLeT2
  have hTPowLeQ : T ^ cH ≤ R.q₀ := le_trans (le_mul_of_one_le_right (le_trans zero_le_one hOneLeTPow7) hOneLeXPow) hTPowMulLe
  have hTLePow : T ≤ T ^ cH := le_self_pow₀ hOneLeT2 (Nat.one_le_iff_ne_zero.mp R.hOneLeCH)
  have hxq : Support2.x ≤ R.q₀ := hXLeT.trans (hTLePow.trans hTPowLeQ)
  have hTLeScT : T ≤ Support2.sc.T := by
    have hp : T ^ (cH + 1) ≤ Support2.sc.T := by rw [hT]; exact R.hXPowLeT
    exact (le_self_pow₀ hOneLeT2 (Nat.succ_ne_zero cH)).trans hp
  have hScTLower := Support2.sc.hundred_le_T
  have hc : cH ≤ c := R.hCHLeC
  have hOneLeH : 1 ≤ Support2.h := le_trans (one_le_pow₀ (by linarith)) hS.hPowLeH
  have hOneLeZ : 1 ≤ R.Z := by linarith [R.hundred_le]
  have hZLeH : R.Z ≤ Support2.h := le_trans (le_self_pow₀ hOneLeZ (by omega)) R.hZPowLeH
  have hcard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hQPowLeZ : (R.q₀ : ℝ) ^ 10 ≤ R.Z :=
    calc (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := pow_le_pow_right₀ hOneLeQ (by omega)
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
      _ ≤ R.Z := R.hZLower
  have hTPowLeBeta : T ^ cH ≤ g.β := by
    refine le_trans ?_ hgMem2
    rw [le_div_iff₀ (by positivity)]
    calc T ^ cH * (R.q₀ : ℝ) ^ 3 ≤ R.q₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hTPowLeQ (by positivity)
      _ = (R.q₀ : ℝ) ^ 4 := by ring
      _ ≤ (R.q₀ : ℝ) ^ 10 := pow_le_pow_right₀ hOneLeQ (by norm_num)
      _ ≤ R.Z := hQPowLeZ
      _ ≤ Support2.h := hZLeH
      _ ≤ Support2.h * Support2.x := le_mul_of_one_le_right (by linarith) hx1
  have hBetaLeH : g.β ≤ Support2.h := hgSpec6.trans (by
    rw [div_le_iff₀ hQZeroPos]
    exact mul_le_mul_of_nonneg_left hxq (by linarith))
  have hBetaTLe : g.β * T ≤ Support2.h * Support2.sc.T := mul_le_mul hBetaLeH hTLeScT (by linarith) (by linarith)
  have hProdPowLe : (g.β * T) ^ cH ≤ (Support2.h * Support2.sc.T) ^ c :=
    (pow_le_pow_left₀ (mul_nonneg g.betaPos.le (by linarith)) hBetaTLe cH).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hOneLeH (by linarith)) hc)
  have hTPowLe6 : T ^ cH ≤ Support2.sc.T ^ c :=
    (pow_le_pow_left₀ (by linarith) hTLeScT cH).trans (pow_le_pow_right₀ (by linarith) hc)
  have hinv : (Support2.sc.T ^ c)⁻¹ ≤ (T ^ cH)⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one hOneLeTPow7) hTPowLe6
  have hWidthPowLe : Support2.w.supportedSet ^ 10 ≤ T := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith [hS.scale_le_S]
  have hY := ZeroEstimates.ScalingConsequences.lo_le_Y_and_seven_le_Y Support2.sc
  have hn : (Support2.sc.n : ℝ) < Support2.x + 1 := by rw [hS.n_eq]; exact Nat.ceil_lt_add_one hx0.le
  have hLogYNonneg : 0 ≤ Real.log Support2.sc.Y := Real.log_nonneg (by linarith [hY.2])
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hx1
  have hLogYLe : Real.log Support2.sc.Y ≤ max B 0 * Real.log Support2.x :=
    hS.hLogBound18.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLogXNonneg)
  have hn1 : ((Support2.sc.n : ℝ) + 1) * Real.log Support2.sc.Y ≤ Support2.x ^ 2 :=
    (mul_le_mul (by linarith) hLogYLe hLogYNonneg (by linarith)).trans (hx₂ _ hxx)
  have hNLogYLe : (Support2.sc.n : ℝ) * Real.log Support2.sc.Y ≤ T := by
    have e : ((Support2.sc.n : ℝ) + 1) * Real.log Support2.sc.Y = Support2.sc.n * Real.log Support2.sc.Y + Real.log Support2.sc.Y := by ring
    nlinarith [sq_nonneg Support2.x]
  have hQPos : (0 : ℝ) < Support2.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Support2.q)
  have hYPowLeQ : Support2.sc.Y ^ (Support2.sc.n + 1) ≤ Support2.q := by
    rw [← Real.log_le_log_iff (pow_pos (by linarith [hY.2]) _) hQPos, Real.log_pow]
    push_cast
    linarith [Support2.xsq_le_log]
  have hBetaTPowLeY : (g.β * T) ^ cH ≤ Support2.sc.Y := (hProdPowLe.trans hS.lamLower).trans hY.1
  have hYProdLeQ : Support2.sc.Y ^ Support2.sc.n * (g.β * T) ^ cH ≤ Support2.q :=
    calc Support2.sc.Y ^ Support2.sc.n * (g.β * T) ^ cH ≤ Support2.sc.Y ^ Support2.sc.n * Support2.sc.Y :=
          mul_le_mul_of_nonneg_left hBetaTPowLeY (pow_nonneg (by linarith [hY.2]) _)
      _ = Support2.sc.Y ^ (Support2.sc.n + 1) := (pow_succ _ _).symm
      _ ≤ Support2.q := hYPowLeQ
  have hQLeExp : (Support2.q : ℝ) ≤ Real.exp T :=
    calc (Support2.q : ℝ) = Real.exp (Real.log Support2.q) := (Real.exp_log hQPos).symm
      _ ≤ Real.exp T := Real.exp_le_exp.2 (Support2.log_two_mul_cube_le.trans hTwoXSqLe)
  let sc₁ := Support2.sc.restrictHeight T hNLogYLe hHundredLeT hTLeScT
  have hW : Support2.w.HasWitnessAtScale cH sc₁ g sc₁.T := by
    refine ⟨⟨?_, hgexp.trans (show (2 : ℝ) ≤ T by linarith), hTPowLeBeta, hProdPowLe.trans hS.lamLower, hProdPowLe.trans hS.lambdaLe, hS.lowerBound4,
      fun P hP => ⟨(hS.thin P hP).1, (hS.thin P hP).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (Nat.cast_nonneg _))⟩, hS.tauLe⟩,
      ZeroEstimates.Field.Quantitative2.Setup2.HasVanishingLift.mono Support2.w hinv hS.hActive2, hWidthPowLe⟩
    show (g.K : ℝ) ≤ T
    rw [hT]
    exact hGProp
  obtain ⟨ζ⟩ := R.exists_nondegenerate_residue_approx τ sc₁ g hW (indicatorProfile2 Support2.a₀ (R.S (.inr bi)) τ) Support2.q (hgClose τ).1 (hgClose τ).2.1 (hgClose τ).2.2
    hYProdLeQ hQLeExp
  have hHundredLeNewT : 100 ≤ R.sc'.T := R.sc'.hundred_le_T
  have hNewTPos : 0 < R.sc'.T := by linarith
  have hOneLeCard : 1 ≤ windowProfileFamily2 := by
    rcases Nat.eq_zero_or_pos windowProfileFamily2 with h0 | h0
    · have h1 : R.Z ^ windowProfileFamily2 = 1 := by
        rw [show R.Z ^ windowProfileFamily2 = R.Z ^ 0 from congrArg (R.Z ^ ·) h0, pow_zero]
      linarith [R.hTPrimeEq]
    · exact h0
  have hZLeT : R.Z ≤ R.sc'.T := by
    rw [R.hTPrimeEq]
    exact le_self_pow₀ hOneLeZ (by omega)
  have hELe : R.sc'.e ≤ (R.sc'.T ^ 4)⁻¹ := by
    rw [R.e'_eq]
    exact inv_anti₀ (pow_pos hNewTPos 4) (pow_le_pow_right₀ (by linarith) R.hFourLeExponent)
  have hτ' : R.sc'.τ ≤ (R.sc'.T ^ 20)⁻¹ := by
    have hTNe : R.sc'.T ≠ 0 := hNewTPos.ne'
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.tauBound2
      _ ≤ ((R.sc'.T ^ 4)⁻¹ / R.sc'.T) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg R.sc'.tPowInvPos.le hNewTPos.le) (div_le_div_of_nonneg_right hELe hNewTPos.le) 4
      _ = (R.sc'.T ^ 20)⁻¹ := by field_simp
  have hTPowLe : T ^ 10 ≤ R.sc'.T :=
    (pow_le_pow_left₀ (by linarith) (hTLePow.trans hTPowLeQ) 10).trans (hQPowLeZ.trans hZLeT)
  have hTPowLe20 : T ^ (4 * 20 + 4) ≤ R.sc'.T ^ 20 :=
    calc T ^ (4 * 20 + 4) ≤ T ^ (10 * 20) := pow_le_pow_right₀ hOneLeT2 (by norm_num)
      _ = (T ^ 10) ^ 20 := pow_mul _ _ _
      _ ≤ R.sc'.T ^ 20 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) hTPowLe 20
  have hτ : R.sc'.τ ≤ (T ^ (4 * 20 + 4))⁻¹ :=
    hτ'.trans (inv_anti₀ (pow_pos (by linarith) _) hTPowLe20)
  have hxe : Support2.x ^ (-(10 * a + 79)) * Support2.x ^ (10 * (a + 8)) = Support2.x := by
    rw [← Real.rpow_add hx0, show -(10 * a + 79) + 10 * (a + 8) = (1 : ℝ) by ring, Real.rpow_one]
  have hB : g.β * T ^ cH ≤ Support2.h * Support2.x ^ (-(10 * a + 79)) :=
    calc g.β * T ^ cH ≤ (Support2.h * Support2.x / R.q₀) * T ^ cH :=
          mul_le_mul_of_nonneg_right hgSpec6 (pow_nonneg (by linarith) _)
      _ ≤ Support2.h * Support2.x ^ (-(10 * a + 79)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hQZeroPos]
          calc Support2.h * Support2.x * T ^ cH
              = Support2.h * (Support2.x ^ (-(10 * a + 79)) * (T ^ cH * Support2.x ^ (10 * (a + 8)))) := by
                rw [show Support2.x ^ (-(10 * a + 79)) * (T ^ cH * Support2.x ^ (10 * (a + 8))) =
                  T ^ cH * (Support2.x ^ (-(10 * a + 79)) * Support2.x ^ (10 * (a + 8))) by ring, hxe]
                ring
            _ ≤ Support2.h * (Support2.x ^ (-(10 * a + 79)) * R.q₀) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hTPowMulLe (Real.rpow_nonneg hx0.le _)) (by linarith)
            _ = Support2.h * Support2.x ^ (-(10 * a + 79)) * R.q₀ := by ring
  rw [R.hOmegaPrimeEq]
  obtain ⟨ζ', -⟩ := ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mono Support2.w ζ (hXPowEq cH).ge hB hXNegPow.ge hτ hXNegPow.ge
  exact ⟨ζ'⟩

end OutputSplit.ComponentNonempty

end ZetaTheory
