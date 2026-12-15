/- Reading edition
Combines a quadratic approximation inequality with inverse power error estimates to bound
the local pairing at infinity below by a scaled squared norm with explicit corrections.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.R.ReducedFiberDistanceEstimates
public import P.ZeroEstimates.P.ProjectiveFiltrationReduction
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SmallDigitFold.SwappedPairingBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold

theorem scaled_sq_sub_errors_le_normalized_sq {t a X N e ε k Or s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < k) (hX : 0 ≤ X)
    (hN : 0 ≤ N) (hApprox34 : |N / k - a * X| ≤ ε) (he : e ≤ ε) (h1 : 3 * ε ≤ a * s) (h2 : 2 * ε ^ 2 ≤ a ^ 2 * s) :
    t * X ^ 2 - t * (X + 1) * s - t * Or / (k * a ^ 2) ≤ t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) := by
  set F := N / k with hF
  have hF0 : 0 ≤ F := div_nonneg hN hk.le
  obtain ⟨hl, hu⟩ := abs_le.mp hApprox34
  have haXNonneg : 0 ≤ a * X := mul_nonneg ha.le hX
  have hsq : (a * X) ^ 2 - 3 * ε * (a * X) - 2 * ε ^ 2 ≤ F ^ 2 - ε * F := by
    nlinarith [mul_nonneg haXNonneg (by linarith : 0 ≤ F - a * X + ε), sq_nonneg (F - a * X - ε / 2), sq_nonneg ε]
  have heF : F ^ 2 - ε * F ≤ F ^ 2 - e * F := by nlinarith [mul_nonneg hF0 (sub_nonneg.mpr he)]
  have h3 : 3 * ε * (a * X) ≤ a * s * (a * X) := mul_le_mul_of_nonneg_right h1 haXNonneg
  have hSqBound : a ^ 2 * (X ^ 2 - (X + 1) * s) ≤ F ^ 2 - e * F := by nlinarith
  have heq : t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) = t * (F ^ 2 - e * F) / a ^ 2 - t * Or / (k * a ^ 2) := by
    rw [hF]; field_simp; ring
  have hleft : t * X ^ 2 - t * (X + 1) * s = t * (a ^ 2 * (X ^ 2 - (X + 1) * s)) / a ^ 2 := by
    field_simp
  rw [heq, hleft]
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSqBound ht) (sq_nonneg a)
  linarith

theorem linear_and_quadratic_error_bounds {β a T : ℝ} (hβ : 0 < β) (hBetaLeA3 : β ≤ a) (hT : 100 ≤ T) :
    3 * (β / T ^ 9 + β / T ^ 100) ≤ a * T ^ (-8 : ℤ) ∧ 2 * (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ a ^ 2 * T ^ (-8 : ℤ) := by
  have hTPos : 0 < T := by linarith
  have hTGeOne : 1 ≤ T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hβ hBetaLeA3
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  set u := (T ^ 8)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hTGeOne)
  have hBetaDivEq : β / T ^ 9 = β * u / T := by rw [hu]; field_simp
  have hBetaDivLe : β / T ^ 9 ≤ a * u / 100 := by
    rw [hBetaDivEq, div_le_div_iff₀ hTPos (by norm_num)]
    have : β * 100 ≤ a * T := mul_le_mul hBetaLeA3 hT (by norm_num) ha.le
    nlinarith
  have hBetaDivMono : β / T ^ 100 ≤ β / T ^ 9 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ hTGeOne (by norm_num))
  have hε0 : 0 ≤ β / T ^ 9 + β / T ^ 100 := by positivity
  have hε : β / T ^ 9 + β / T ^ 100 ≤ a * u / 50 := by linarith
  have hau : 0 ≤ a * u := by positivity
  refine ⟨by linarith, ?_⟩
  have hsq : (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ (a * u / 50) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have huSqLe : u ^ 2 ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left huSqLe (sq_nonneg a)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

theorem norm_sq_sub_errors_le_local_pairing_infty2 {Or : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → S.res.filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc (D.transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.transfer16.τ) (some (.inr ()), D.transfer16.τ))
      D.transfer16.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.transfer16.betaScale2) :
    t * norm2 (S.reduce2 x) ^ 2 - t * (norm2 (S.reduce2 x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.transfer16.betaScale2 ^ 2) ≤
      ProjectiveFiltration.localPairing OnePoint.infty (t • S.reduce2 x) D.projectiveFiltration := by
  have hβ : 0 < g.β := g.betaPos
  have hScalePos : 0 < D.transfer16.betaScale2 := lt_of_lt_of_le hβ D.transfer16.betaLower
  have ha₀ : ((D.transfer16.betaScale2.toNNReal : ℝ≥0) : ℝ) = D.transfer16.betaScale2 := Real.coe_toNNReal _ hScalePos.le
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPowGtOne : (1 : ℝ) < sc.T ^ 60 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk : 2 ≤ D.cur.k := by
    rw [D.cur.hk]; exact Nat.lt_ceil.mpr (by exact_mod_cast hTPowGtOne)
  have hkPos : (0 : ℝ) < D.cur.k := by exact_mod_cast (by omega : 0 < D.cur.k)
  set rotMatrix : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hgm
  have hDetOne : rotMatrix.det = 1 := by simp [hgm, Matrix.det_fin_two]
  have hgx : rotMatrix.map p.1.ι = chartMatrix (OnePoint.infty : OnePoint (algClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgm, chartMatrix]
  have hz : kernelVector (toF rotMatrix : Matrix (Fin 2) (Fin 2) L) = (-1, 0) := by
    simp [hgm, kernelVector, toF]
  have hoff : D.cur.D.IsAdapted (kernelVector (toF rotMatrix : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hz]
    refine ⟨by simp, fun v => ?_⟩
    simp [LocalModels.Data2.ratio_scalar_descends, D.cur.hg v, toF, upperShear2]
  have hR : ∀ v, D.cur.D.R v ≤ D.transfer16.R₀ := fun v => (D.cur.hR v).le
  have hLeMaxLeft : 2 * (D.transfer16.R₀ + 3) ≤ max (2 * (D.transfer16.R₀ + 3)) (2 * betaScaleIndex sc g) := le_max_left _ _
  have hLeMaxRight : 2 * betaScaleIndex sc g ≤ max (2 * (D.transfer16.R₀ + 3)) (2 * betaScaleIndex sc g) := le_max_right _ _
  have htLe : t ≤ D.transfer16.betaScale2.toNNReal := by rw [← NNReal.coe_le_coe, ha₀]; exact ht
  have key := S.res.le_localPairing_scaledReduction_smul (Φ := S.reduce2 x) D.cur.D hk hR D.transfer16.betaScale2.toNNReal hDetOne hgx hoff hLeMaxLeft
    (hOr _ hLeMaxRight) le_rfl htLe
  have hf : D.cur.D.supportFiltration.eval2 (kernelVector (toF rotMatrix : Matrix (Fin 2) (Fin 2) L)) = D.cur.D.supportFiltration.eval2 (1, 0) := by
    rw [hz, show ((-1 : L), (0 : L)) = (-1 : L) • ((1 : L), (0 : L)) by simp,
      ZeroEstimates.support_generic_fiber_smul D.cur.D _ (by norm_num)]
  have hVecNe : ((1 : L), (0 : L)) ≠ 0 := by simp
  have hNormEq : norm2 (S.res.projectiveReduction D.cur.D.supportFiltration) = norm2 (D.cur.D.supportFiltration.eval2 (1, 0)) := S.res.normFromZero_projectiveReduction _ hVecNe
  rw [hf, hNormEq, ha₀] at key
  have hinf := D.cur.hSwapInvariant x hx
  have hMean := D.cur.mean (1, 0) hVecNe
  have hInvCoe : (((D.cur.k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (D.cur.k : ℝ)⁻¹ := by simp
  have hDistLe : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.supportFiltration.eval2 (1, 0)) ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.supportFiltration.eval2 (1, 0)).center2) ≤
      g.β / sc.T ^ 100 := by
    rw [MetricCone.dist_smul_smul, hInvCoe, dist_comm, AuxiliaryTheory.PrimeCoordinates.ForwardStep.dist_centered_eq_abs_first_moment, inv_mul_le_iff₀ hkPos]
    calc _ ≤ D.cur.k * g.β / sc.T ^ 100 := hMean
      _ = _ := by ring
  have hd : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.supportFiltration.eval2 (1, 0)) (D.transfer16.betaScale2.toNNReal • x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have := dist_triangle ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.supportFiltration.eval2 (1, 0))
      ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.supportFiltration.eval2 (1, 0)).center2) (D.transfer16.betaScale2.toNNReal • x)
    linarith
  have he1 : dist (S.res.restrictValue ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.supportFiltration.eval2 (1, 0))) (D.transfer16.betaScale2.toNNReal • S.reduce2 x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have hs : D.transfer16.betaScale2.toNNReal • S.reduce2 x = S.res.restrictValue (D.transfer16.betaScale2.toNNReal • x) :=
      (S.res.reduce_smul _ _).symm
    rw [hs]
    exact (S.res.reduceFiltration_dist_le _ _).trans hd
  have hx0 : norm2 x = norm2 (S.reduce2 x) := (S.res.degree_reduce x).2.symm
  have hApprox34 : |norm2 (D.cur.D.supportFiltration.eval2 (1, 0)) / D.cur.k - D.transfer16.betaScale2 * norm2 (S.reduce2 x)| ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have h0 := abs_dist_sub_le ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.supportFiltration.eval2 (1, 0)) (D.transfer16.betaScale2.toNNReal • x) 0
    have e1 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.supportFiltration.eval2 (1, 0)) 0 = norm2 (D.cur.D.supportFiltration.eval2 (1, 0)) / D.cur.k := by
      change norm2 ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.supportFiltration.eval2 (1, 0)) = _
      rw [MetricCone.normOf_smul, hInvCoe]; ring
    have e2 : dist (D.transfer16.betaScale2.toNNReal • x) 0 = D.transfer16.betaScale2 * norm2 (S.reduce2 x) := by
      change norm2 (D.transfer16.betaScale2.toNNReal • x) = _
      rw [MetricCone.normOf_smul, ha₀, hx0]
    rw [e1, e2] at h0
    exact h0.trans hd
  obtain ⟨h1, h2⟩ := linear_and_quadratic_error_bounds hβ D.transfer16.betaLower hT
  refine le_trans ?_ key
  exact scaled_sq_sub_errors_le_normalized_sq t.2 hScalePos hkPos (normOf_nonneg _) (normOf_nonneg _) hApprox34 he1 h1 h2

end ZetaTheory.SmallDigitFold.SwappedPairingBounds
