/- Reading edition
Defines a rescaled saturated step family and a distance plus pairing cost, then bounds the
family defect and the norm deficit by this cost when the filtration is trivial outside a
window.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights
public import P.Zeta.J.JetDistanceLowerBound
public import P.Zeta.T.TranslatedJetDistanceBounds
public import P.Zeta.R.RoundedStageNormComputation
public import P.Zeta.T.TranslatedFiltrationNormBounds
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

def scaledStepFamily (c : SaturatedFiltration M) (κ : ℝ) (radius8 : ℕ) (θ : ℝ) : ℕ → SaturatedFamily M :=
  fun i => c.step (κ * ((i : ℝ) - radius8 - θ))

def windowCostBound (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (κ : ℝ) (b : ℕ) (z a' : M.F) : ℝ :=
  dist z a' + √(norm2 a' ^ 2 + c.genericInner c / κ ^ 2 - 2 * c.localPairing g a' / κ) + b

theorem defect_bound_of_trunc_support (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    (htop : ∀ x ≤ -κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊥) {z : M.F} (hz : IsIntegerStep z radius8) (a' : M.F) :
    sampledJetDimLoss g radius8 b (scaledStepFamily c κ radius8 θ) z ≤ windowCostBound c g κ b z a' ∧
      norm2 (z.translate2 radius8) ^ 2 - weightedGrowthSum radius8 b (scaledStepFamily c κ radius8 θ) ≤
        2 * (2 * radius8 : ℕ) * windowCostBound c g κ b z a' := by
  set D := windowCostBound c g κ b z a' with hDDef
  set δ := sampledJetDimLoss g radius8 b (scaledStepFamily c κ radius8 θ) z with hδ
  set N := weightedGrowthSum radius8 b (scaledStepFamily c κ radius8 θ) with hN
  set twiceR : ℝ := ((2 * radius8 : ℕ) : ℝ) with hDoubleRDef
  obtain ⟨avgFirst, avgSecond, hD⟩ := JetComparison.dist_le2 hM c hg hκ hb hBDvd hθ hNormEstimate htop hbot hz a'
  obtain ⟨epsilonTwo, hε2, hEpsilonTwoSpec⟩ := JetComparison.dist_stage_zero_le_sqrt_mul hM c hg hκ hb hBDvd hθ hNormEstimate htop hbot
  have hD0 : 0 ≤ D := by
    rw [hDDef]; unfold windowCostBound; positivity
  have hShiftedJetDistLe : ∀ q : ℕ, 1 ≤ q →
      dist (shiftedJetFiltration (z.translate2 radius8) q) (JetComparison.composeLeft c g hg hκ b radius8 θ q) ≤ √(q : ℝ) * (D + avgFirst q) := by
    intro q hq
    have := hD q hq
    rw [hDDef]; unfold windowCostBound
    exact this
  constructor
  ·
    have hlim : Filter.Tendsto (fun q : ℕ => D + avgFirst q + twiceR * δ / q) Filter.atTop (nhds (D + 0 + 0)) :=
      (tendsto_const_nhds.add avgSecond).add (tendsto_const_div_atTop_nhds_zero_nat (twiceR * δ))
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2 * radius8 + 1, fun q hq => ?_⟩)
    have hOneLeQ : 1 ≤ q := by omega
    have hq' : (0 : ℝ) < q := by exact_mod_cast hOneLeQ
    have hS : ((q : ℝ) - twiceR) * δ ≤ √(q : ℝ) * dist (shiftedJetFiltration (z.translate2 radius8) q) (JetComparison.composeLeft c g hg hκ b radius8 θ q) :=
      JetComparison.excess_mul_le_sqrt_dist hM c hg hκ hb hBDvd hθ hNormEstimate htop hbot hz (by omega)
    have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq'.le
    have h1 : ((q : ℝ) - twiceR) * δ ≤ q * (D + avgFirst q) := by
      calc ((q : ℝ) - twiceR) * δ ≤ √(q : ℝ) * (√(q : ℝ) * (D + avgFirst q)) :=
            hS.trans (mul_le_mul_of_nonneg_left (hShiftedJetDistLe q hOneLeQ) (Real.sqrt_nonneg _))
        _ = q * (D + avgFirst q) := by rw [← mul_assoc, hsq]
    rw [show D + avgFirst q + twiceR * δ / q = ((D + avgFirst q) * q + twiceR * δ) / q by field_simp, le_div_iff₀ hq']
    nlinarith
  ·
    have hNormNonneg : 0 ≤ norm2 (z.translate2 radius8) := dist_nonneg
    have hnR : norm2 (z.translate2 radius8) ≤ twiceR := JetComparison.normFromZero_translate_le hM hz
    have hNNonneg : 0 ≤ N := JetComparison.growthWeightedSum_nonneg _
    have hlim : Filter.Tendsto (fun q : ℕ => D + √N + (avgFirst q + epsilonTwo q)) Filter.atTop (nhds (D + √N + (0 + 0))) :=
      tendsto_const_nhds.add (avgSecond.add hε2)
    rw [add_zero, add_zero] at hlim
    have hn : norm2 (z.translate2 radius8) ≤ D + √N := by
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hq' : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
      have hDistZero : dist (shiftedJetFiltration (z.translate2 radius8) q) (shiftedJetFiltration (0 : M.F) q) = √(q : ℝ) * norm2 (z.translate2 radius8) :=
        dist_shiftedJetFiltration _ _ q
      have hJetTriangle := dist_triangle (shiftedJetFiltration (z.translate2 radius8) q) (JetComparison.composeLeft c g hg hκ b radius8 θ q) (shiftedJetFiltration (0 : M.F) q)
      have h2 : √(q : ℝ) * norm2 (z.translate2 radius8) ≤ √(q : ℝ) * (D + √N + (avgFirst q + epsilonTwo q)) := by
        have := hEpsilonTwoSpec q hq
        rw [← hDistZero]
        calc _ ≤ _ := hJetTriangle
          _ ≤ √(q : ℝ) * (D + avgFirst q) + √(q : ℝ) * (√N + epsilonTwo q) := add_le_add (hShiftedJetDistLe q hq) this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hq'
    have hsN : √N ^ 2 = N := Real.sq_sqrt hNNonneg
    have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
    rcases le_or_gt (norm2 (z.translate2 radius8)) (√N) with hle | hlt
    · have : norm2 (z.translate2 radius8) ^ 2 ≤ N := by rw [← hsN]; exact pow_le_pow_left₀ hNormNonneg hle 2
      have : 0 ≤ 2 * twiceR * D := by positivity
      push_cast at this ⊢
      nlinarith
    · have hsum : norm2 (z.translate2 radius8) + √N ≤ 2 * twiceR := by linarith
      have hdiff : norm2 (z.translate2 radius8) - √N ≤ D := by linarith
      have hfac : norm2 (z.translate2 radius8) ^ 2 - N = (norm2 (z.translate2 radius8) - √N) * (norm2 (z.translate2 radius8) + √N) := by
        linear_combination hsN
      have : (norm2 (z.translate2 radius8) - √N) * (norm2 (z.translate2   radius8) + √N) ≤ D * (2 * twiceR) :=
        mul_le_mul hdiff hsum (by linarith) hD0
      have hR : (2 : ℝ) * ((2 * radius8 : ℕ) : ℝ) * D = D * (2 *        twiceR) := by rw [hDoubleRDef]; ring
      rw [hR, hfac]
      exact this

end ZetaTheory.Probabilistic
