/- Reading edition
From `ScaleConditions2` derives `sc.T ^ 2 ≤ g.β`. With admissibility and grid
parameters, the bounds are antitone in the exponent. Under the stated radius bounds,
`ϖ` lies between `sc.T` and `sc.G`. From `Real.log (g.β * sc.T) ≤ Θ` it derives
`sc.T ≤ Real.exp Θ`. Warnings: `hBalance3` binds `ScaleConditions2`, `hT` binds
admissibility of `sc`, `hLogLe33` binds both `1 ≤ g.β * sc.T` and the logarithm bound,
and `sc.threshold_le_half` states `sc.T ≤ sc.G`, with no half.
-/

module
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.P.ParameterMonotonicity

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.Full2.ConeApproximationAssembly.ScaleConsequences2

open ZeroEstimates

theorem t_sq_le_beta {c₀ : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hBalance3 : ScaleConditions2 c₀ sc g) : sc.T ^ 2 ≤ g.β := by
  have hTPos : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hx0 : 0 ≤ sc.e / sc.T := div_nonneg sc.tPowInvPos.le hTPos.le
  have hx : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    calc sc.e / sc.T ≤ (1 / sc.T) / sc.T := by gcongr; exact sc.power_bound
      _ = 1 / sc.T ^ 2 := by ring
  have hx1 : 1 / sc.T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sc.hundred_le_T]
  have h4 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 2 :=
    calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
          pow_le_pow_of_le_one hx0 (hx.trans hx1) (by norm_num)
      _ = sc.e / sc.T := pow_one _
      _ ≤ 1 / sc.T ^ 2 := hx
  have hinv : g.β⁻¹ ≤ (sc.T ^ 2)⁻¹ :=
    (hBalance3.1.2.trans (sc.tauBound2.trans h4)).trans_eq (one_div _)
  exact (inv_le_inv₀ g.betaPos (by positivity)).1 hinv

theorem wide_scale_params_mono {c₀ c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hcc : c' ≤ c) (hBalance3 : ScaleConditions2 c₀ sc g)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hW : GridParameters c sc g sc.T) (hG : (g.β * sc.T) ^ c ≤ sc.G) (hΛ : sc.G ^ c ≤ sc.ω.Λ) :
    GridParameters c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ sc.G ^ c' ≤ sc.ω.Λ := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) (t_sq_le_beta hBalance3)
  have hLogLe33 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hOneLeG : 1 ≤ sc.G := hOneLeT.trans sc.threshold_le_half
  exact ⟨ZetaTheory.Full2.SaturationEstimates.RampProfileFacts.wide_scale_parameters_antitone hcc hW, (pow_le_pow_right₀ hLogLe33 hcc).trans hG,
    (pow_le_pow_right₀ hOneLeG hcc).trans hΛ⟩

theorem varpi_between_T_and_G {c₀ : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hBalance3 : ScaleConditions2 c₀ sc g) (hT : PrimePowerApproximation.isAdmissible2 sc) {ϖ : ℝ≥0}
    {i₀ R : ℕ} (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R)
    (hRLe : (R : ℝ) ≤ sc.G ^ 3) : sc.T ≤ ϖ ∧ (ϖ : ℝ) ≤ sc.G := by
  have hβ := t_sq_le_beta hBalance3
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeExpIndexEta : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hGPos : 0 < sc.G := by linarith [sc.threshold_le_half]
  constructor
  · rw [hϖ]
    have h1 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.betaPos.le hOneLeExpIndexEta
    have h2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
    linarith
  · have h : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := (hR.trans hRLe).trans_eq (by ring)
    exact le_of_mul_le_mul_right h (by positivity)

theorem T_le_exp_of_log_beta_mul_le {c₀ : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hBalance3 : ScaleConditions2 c₀ sc g) (hT : PrimePowerApproximation.isAdmissible2 sc) {Θ : ℝ}
    (hLogLe33 : Real.log (g.β * sc.T) ≤ Θ) : sc.T ≤ Real.exp Θ := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) (t_sq_le_beta hBalance3)
  have hpos : 0 < g.β * sc.T := mul_pos g.betaPos (by linarith)
  have h := (Real.log_le_iff_le_exp hpos).1 hLogLe33
  have h' : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hOneLeBeta
  linarith

end ZetaTheory.Full2.ConeApproximationAssembly.ScaleConsequences2

end
