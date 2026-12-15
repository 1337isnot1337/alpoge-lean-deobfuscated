/- Reading edition
Defines a doubled distance plus pairing cost and bounds the defect of the rescaled step
family and the associated norm deficit by it, without requiring the filtration to be
trivial outside a window.
-/

module

public import P.Zeta.S.ScaledFamilyDefectBoundTruncated
public import P.Zeta.C.ClampedStageCeilingInvariance
public import P.Zeta.C.ClampedStageEstimates
public import P.Zeta.C.ClampedStageNormComputation
public import P.Zeta.T.TranslatedFiltrationNormBounds
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

def doubledCostBound (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (κ : ℝ) (b : ℕ) (z a' : M.F) : ℝ :=
  2 * (dist z a' + √(norm2 a' ^ 2 + c.genericInner c / κ ^ 2 - 2 * c.localPairing g a' / κ)) + b

theorem defect_bound_general (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    {z : M.F} (hz : IsIntegerStep z radius8) (a' : M.F) :
    sampledJetDimLoss g radius8 b (scaledStepFamily c κ radius8 θ) z ≤ doubledCostBound c g κ b z a' ∧
      norm2 (z.translate2 radius8) ^ 2 - weightedGrowthSum radius8 b (scaledStepFamily c κ radius8 θ) ≤
        2 * (2 * radius8 : ℕ) * doubledCostBound c g κ b z a' := by
  set D := doubledCostBound c g κ b z a' with hDDef
  set δ := sampledJetDimLoss g radius8 b (scaledStepFamily c κ radius8 θ) z with hδ
  set N := weightedGrowthSum radius8 b (scaledStepFamily c κ radius8 θ) with hN
  set doubleIndex : ℝ := ((2 * radius8 : ℕ) : ℝ) with hDoubleRDef
  obtain ⟨firstError, hErrorBound, hD⟩ := ClampedStage.dist_le2 hM c hg hκ hb hBDvd hθ hNormEstimate hz a'
  obtain ⟨secondError, hε2, hSecondBound⟩ := ClampedStage.dist_stage_zero_le_sqrt_mul hM c hg hκ hb hBDvd hθ hNormEstimate
  have hD0 : 0 ≤ D := by
    rw [hDDef]; unfold doubledCostBound; positivity
  have hJetDist : ∀ q : ℕ, 1 ≤ q →
      dist (shiftedJetFiltration (z.translate2 radius8) q) (ClampedStage.clampedCombinedStage c g hg hκ b radius8 θ q) ≤ √(q : ℝ) * (D + firstError q) := by
    intro q hq
    have := hD q hq
    rw [hDDef]; unfold doubledCostBound
    exact this
  constructor
  ·
    have hlim : Filter.Tendsto (fun q : ℕ => D + firstError q + doubleIndex * δ / q) Filter.atTop (nhds (D + 0 + 0)) :=
      (tendsto_const_nhds.add hErrorBound).add (tendsto_const_div_atTop_nhds_zero_nat (doubleIndex * δ))
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2 * radius8 + 1, fun q hq => ?_⟩)
    have hOneLeQ : 1 ≤ q := by omega
    have hq' : (0 : ℝ) < q := by exact_mod_cast hOneLeQ
    have hS : ((q : ℝ) - doubleIndex) * δ ≤ √(q : ℝ) * dist (shiftedJetFiltration (z.translate2 radius8) q) (ClampedStage.clampedCombinedStage c g hg hκ b radius8 θ q) :=
      ClampedStage.excess_mul_le_sqrt_dist hM c hg hκ hb hBDvd hθ hNormEstimate hz (by omega)
    have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq'.le
    have h1 : ((q : ℝ) - doubleIndex) * δ ≤ q * (D + firstError q) := by
      calc ((q : ℝ) - doubleIndex) * δ ≤ √(q : ℝ) * (√(q : ℝ) * (D + firstError q)) :=
            hS.trans (mul_le_mul_of_nonneg_left (hJetDist q hOneLeQ) (Real.sqrt_nonneg _))
        _ = q * (D + firstError q) := by rw [← mul_assoc, hsq]
    rw [show D + firstError q + doubleIndex * δ / q = ((D + firstError q) * q + doubleIndex * δ) / q by field_simp, le_div_iff₀ hq']
    nlinarith
  ·
    have hNormNonneg : 0 ≤ norm2 (z.translate2 radius8) := dist_nonneg
    have hnR : norm2 (z.translate2 radius8) ≤ doubleIndex := JetComparison.normFromZero_translate_le hM hz
    have hNNonneg : 0 ≤ N := JetComparison.growthWeightedSum_nonneg _
    have hlim : Filter.Tendsto (fun q : ℕ => D + √N + (firstError q + secondError q)) Filter.atTop (nhds (D + √N + (0 + 0))) :=
      tendsto_const_nhds.add (hErrorBound.add hε2)
    rw [add_zero, add_zero] at hlim
    have hn : norm2 (z.translate2 radius8) ≤ D + √N := by
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hq' : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
      have hDistZero : dist (shiftedJetFiltration (z.translate2 radius8) q) (shiftedJetFiltration (0 : M.F) q) = √(q : ℝ) * norm2 (z.translate2 radius8) :=
        dist_shiftedJetFiltration _ _ q
      have hTriangle := dist_triangle (shiftedJetFiltration (z.translate2 radius8) q) (ClampedStage.clampedCombinedStage c g hg hκ b radius8 θ q) (shiftedJetFiltration (0 : M.F) q)
      have h2 : √(q : ℝ) * norm2 (z.translate2 radius8) ≤ √(q : ℝ) * (D + √N + (firstError q + secondError q)) := by
        have := hSecondBound q hq
        rw [← hDistZero]
        calc _ ≤ _ := hTriangle
          _ ≤ √(q : ℝ) * (D + firstError q) + √(q : ℝ) * (√N + secondError q) := add_le_add (hJetDist q hq) this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hq'
    have hsN : √N ^ 2 = N := Real.sq_sqrt hNNonneg
    have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
    rcases le_or_gt (norm2 (z.translate2 radius8)) (√N) with hle | hlt
    · have : norm2 (z.translate2 radius8) ^ 2 ≤ N := by rw [← hsN]; exact pow_le_pow_left₀ hNormNonneg hle 2
      have : 0 ≤ 2 * doubleIndex * D := by positivity
      push_cast at this ⊢
      nlinarith
    · have hsum : norm2 (z.translate2 radius8) + √N ≤ 2 * doubleIndex := by linarith
      have hdiff : norm2 (z.translate2 radius8) - √N ≤ D := by linarith
      have hfac : norm2 (z.translate2 radius8) ^ 2 - N = (norm2 (z.translate2 radius8) - √N) * (norm2 (z.translate2 radius8) + √N) := by
        linear_combination hsN
      have : (norm2 (z.translate2 radius8) - √N) * (norm2 (z.translate2   radius8) + √N) ≤ D * (2 * doubleIndex) :=
        mul_le_mul hdiff hsum (by linarith) hD0
      have hR : (2 : ℝ) * ((2 * radius8 : ℕ) : ℝ) * D = D * (2 *        doubleIndex) := by rw [hDoubleRDef]; ring
      rw [hR, hfac]
      exact this

end ZetaTheory.Probabilistic
