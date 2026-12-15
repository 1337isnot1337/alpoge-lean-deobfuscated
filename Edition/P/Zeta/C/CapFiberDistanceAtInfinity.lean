/- Reading edition
Uses invariance of generic fibers under nonzero scaling and a quadratic identity to bound
distance at infinity for a good point with swapped profiles.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.R.ReducedFiberDistanceEstimates
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SmallDigitFold.InfinityFiberBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

theorem generic_fiber_smul_of_ne_zero {K : Type} [Field K] {M : FiniteRankModel.{0} K} (h : SaturatedFiltration M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.eval2 (a • q) = h.eval2 q := by
  apply Filtration2.ext
  funext b
  simp only [LocalModels.SaturatedFiltration.eval2, IsFiltration.toFiltration_step]
  exact LocalModels.SaturatedFamily.eval_smul_of_ne_zero _ q ha

theorem normalized_sq_sum_sub_double_eq (a k n Or X : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    (a⁻¹ * (k⁻¹ * n)) ^ 2 + (n / (k * a)) ^ 2 - 2 * ((n ^ 2 / k - Or - 0 * X) / (k * a ^ 2)) =
      (2 * Or / k) / a ^ 2 := by
  field_simp
  ring

theorem dist_generic_fiber_infty_le {Or : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → S.res.filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc (D.transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.transfer16.τ) (some (.inr ()), D.transfer16.τ))
      D.transfer16.V x) :
    dist (D.projectiveFiltration.eval2 OnePoint.infty) (S.reduce2 x) ≤ D.hThirdOpposite + √(2 * Or / D.cur.k) / D.transfer16.betaScale2 := by
  set Z := S.res with hDataZ
  set h := D.cur.D.supportFiltration with hh
  set k := D.cur.k with hKEqCard
  set a : ℝ≥0 := D.transfer16.betaScale2.toNNReal with hA6
  have hβ := g.betaPos
  have hBetaLeActivity : g.β ≤ D.transfer16.betaScale2 := D.transfer16.betaLower
  have hActivityPos : 0 < D.transfer16.betaScale2 := lt_of_lt_of_le hβ hBetaLeActivity
  have hACoe : (a : ℝ) = D.transfer16.betaScale2 := Real.coe_toNNReal _ hActivityPos.le
  have ha : 0 < a := by rw [← NNReal.coe_pos, hACoe]; exact hActivityPos
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTwoLeK : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
      calc (2 : ℝ) ≤ 100 := by norm_num
        _ ≤ sc.T := hT
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ (⌈sc.T ^ 60⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    rw [hKEqCard, D.cur.hk]
    exact_mod_cast h2
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set swapMatrix : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hMatDef
  have hDetOne : swapMatrix.det = 1 := by simp [hMatDef, Matrix.det_fin_two]
  have hgx : swapMatrix.map p.1.ι = chartMatrix (OnePoint.infty : OnePoint (algClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hMatDef, chartMatrix]
  have hKernelEq : kernelVector (toF swapMatrix : Matrix (Fin 2) (Fin 2) L) = (-1 : L) • ((1, 0) : L × L) := by
    simp [hMatDef, kernelVector, toF]
  have hoff : D.cur.D.IsAdapted (kernelVector (toF swapMatrix : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hKernelEq]
    refine ⟨by simp, fun v => ?_⟩
    simp [LocalModels.Data2.ratio_scalar_descends, D.cur.hg v, upperShear2, toF]
  have hFiberEq : h.eval2 (kernelVector (toF swapMatrix : Matrix (Fin 2) (Fin 2) L)) = h.eval2 (1, 0) := by
    rw [hKernelEq]; exact generic_fiber_smul_of_ne_zero h _ (by norm_num)
  have hR : ∀ v, D.cur.D.R v ≤ D.transfer16.R₀ := fun v => (D.cur.hR v).le
  have hOrBound : Z.filtrationDefect h OnePoint.infty (max (2 * (D.transfer16.R₀ + 3)) (2 * betaScaleIndex sc g)) ≤ Or :=
    hOr _ (le_max_right _ _)
  set u : w.W.M.F := (k : ℝ≥0)⁻¹ • h.eval2 (1, 0) with hu
  set Φ := a⁻¹ • Z.restrictValue u with hΦ
  have hScaleEq : a • Φ = Z.restrictValue u := by rw [hΦ, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he : dist (Z.restrictValue ((k : ℝ≥0)⁻¹ • h.eval2 (kernelVector (toF swapMatrix : Matrix (Fin 2) (Fin 2) L)))) (a • Φ) ≤ 0 := by
    rw [hFiberEq, hScaleEq, dist_self]
  have key := ReductionData6.dist_scaledReduction_fiber_sq_le Z D.cur.D hTwoLeK hR ha hDetOne hgx hoff (le_max_left _ _) hOrBound he
  rw [hFiberEq] at key
  have hNormPhi : norm2 Φ = (a : ℝ)⁻¹ * ((k : ℝ)⁻¹ * norm2 (h.eval2 (1, 0))) := by
    rw [hΦ, MetricCone.normOf_smul, (ReductionData6.degree_reduce Z u).2, hu, MetricCone.normOf_smul]
    simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have hNormChain : norm2 (Z.normalizedProjectiveFiltration h k a) = norm2 (h.eval2 (1, 0)) / ((k : ℝ) * a) := by
    rw [ReductionData6.normFromZero_scaledReduced, ReductionData6.normFromZero_projectiveReduction Z h (p := ((1, 0) : L × L)) (by simp)]
  rw [hNormPhi, hNormChain] at key
  have hDistSq : dist ((Z.normalizedProjectiveFiltration h k a).eval2 OnePoint.infty) Φ ^ 2 ≤ (2 * Or / k) / (a : ℝ) ^ 2 := by
    exact key.trans (le_of_eq (normalized_sq_sum_sub_double_eq (a : ℝ) (k : ℝ) (norm2 (h.eval2 (1, 0))) Or (norm2 (Z.projectiveReduction h))
      (NNReal.coe_pos.2 ha).ne' hKPos.ne'))
  have hDist : dist ((Z.normalizedProjectiveFiltration h k a).eval2 OnePoint.infty) Φ ≤ √(2 * Or / k) / a := by
    have hs : √((2 * Or / k) / (a : ℝ) ^ 2) = √(2 * Or / k) / a := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg a)]
    rw [← hs, ← abs_of_nonneg (dist_nonneg (x := (Z.normalizedProjectiveFiltration h k a).eval2 OnePoint.infty) (y := Φ))]
    exact Real.abs_le_sqrt hDistSq
  have hfi : dist ((k : ℝ≥0)⁻¹ • (h.eval2 (1, 0)).center2) (a • x) ≤ g.β / sc.T ^ 9 := D.cur.hSwapInvariant x hx
  have hMeanBound : |(h.eval2 (1, 0)).mean2| ≤ k * g.β / sc.T ^ 100 := D.cur.mean (1, 0) (by simp)
  have hDistMean : dist u ((k : ℝ≥0)⁻¹ • (h.eval2 (1, 0)).center2) = (k : ℝ)⁻¹ * |(h.eval2 (1, 0)).mean2| := by
    rw [hu, MetricCone.dist_smul_smul, dist_comm, ForwardStep.dist_centered_eq_abs_first_moment]
    simp
  have hTPos : 0 < sc.T := by linarith
  have hTPowNinePos : 0 < sc.T ^ 9 := pow_pos hTPos 9
  have hTPowLe : sc.T ^ 9 ≤ sc.T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hDistBound : dist u (a • x) ≤ 2 * g.β / sc.T ^ 9 := by
    have h1 := dist_triangle u ((k : ℝ≥0)⁻¹ • (h.eval2 (1, 0)).center2) (a • x)
    have h2 : (k : ℝ)⁻¹ * |(h.eval2 (1, 0)).mean2| ≤ g.β / sc.T ^ 9 := by
      calc (k : ℝ)⁻¹ * |(h.eval2 (1, 0)).mean2| ≤ (k : ℝ)⁻¹ * (k * g.β / sc.T ^ 100) :=
            mul_le_mul_of_nonneg_left hMeanBound (inv_nonneg.2 hKPos.le)
        _ = g.β / sc.T ^ 100 := by field_simp
        _ ≤ g.β / sc.T ^ 9 := div_le_div_of_nonneg_left hβ.le hTPowNinePos hTPowLe
    rw [hDistMean] at h1
    have : 2 * g.β / sc.T ^ 9 = g.β / sc.T ^ 9 + g.β / sc.T ^ 9 := by ring
    linarith
  have hDistPhi : dist Φ (Z.restrictValue x) ≤ D.hThirdOpposite := by
    have h1 : (a : ℝ) * dist Φ (Z.restrictValue x) ≤ 2 * g.β / sc.T ^ 9 := by
      rw [← MetricCone.dist_smul_smul, hScaleEq, ← ReductionData6.reduce_smul]
      exact (ReductionData6.reduceFiltration_dist_le Z _ _).trans hDistBound
    have h2 : (a : ℝ) * dist Φ (Z.restrictValue x) ≤ (a : ℝ) * (2 / sc.T ^ 9) := by
      refine h1.trans ?_
      rw [mul_div_assoc', mul_comm (a : ℝ) 2]
      exact div_le_div_of_nonneg_right (by rw [hACoe]; linarith) hTPowNinePos.le
    have h3 := le_of_mul_le_mul_left h2 (NNReal.coe_pos.2 ha)
    refine h3.trans (le_of_eq_of_le rfl ?_)
    unfold SphereCapData.hThirdOpposite
    have hz : sc.T ^ (-9 : ℤ) = (sc.T ^ 9)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz]
    have : 0 < (sc.T ^ 9)⁻¹ := inv_pos.2 hTPowNinePos
    rw [div_eq_mul_inv]
    linarith
  have hξ : D.projectiveFiltration = Z.normalizedProjectiveFiltration h k a := rfl
  have hResEq : S.reduce2 x = Z.restrictValue x := rfl
  rw [hξ, hResEq, ← hACoe]
  calc dist ((Z.normalizedProjectiveFiltration h k a).eval2 OnePoint.infty) (Z.restrictValue x)
      ≤ dist ((Z.normalizedProjectiveFiltration h k a).eval2 OnePoint.infty) Φ + dist Φ (Z.restrictValue x) := dist_triangle _ _ _
    _ ≤ √(2 * Or / k) / a + D.hThirdOpposite := add_le_add hDist hDistPhi
    _ = D.hThirdOpposite + √(2 * Or / k) / a := add_comm _ _

end ZetaTheory.SmallDigitFold.InfinityFiberBound
