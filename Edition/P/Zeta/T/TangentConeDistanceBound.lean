/- Reading edition
Bounds the distance between the normalized three-point fibre interpolation evaluation
and the column-cutoff cone sum evaluation by `100 * (r + 1)` times δ plus a square-root
term involving δ, the partition norm, n and log p. Name warnings: `Scheme2`, `coneSum2`,
and `IsSaturated2` are shared names whose suffixes carry no meaning here, and
`hSqrtBEstimate` first states a square root is nonnegative, then bounds a square root.
-/

module
public import P.Zeta.T.TangentConeDistanceSquaredBound
public import P.Zeta.S.ShiftedProfilesAndInterpolationBounds
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.SaturationEstimates
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.IsSaturated2

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem dist_tangentCone_le_sqrt (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r)
    (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : AdmissibleBandProfile p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (hApproxLeAll : ∀ k ≤ r, ApproxLe δ (ZeroEstimates.Cone.coneSum2 S n (shiftMonomialRows r k (totalDegreeCutoffMonomialTable r (r - k) k f))) (normalizedThreePointFibreInterp S n ϖ r 0 f))
    (h0 : ∀ E : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (normalizedThreePointFibreInterp S n ϖ r 0 f E)) ≤ δ)
    {E : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hE : Uniform2 E) :
    dist (normalizedThreePointFibreInterp S n ϖ r 0 f E) (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) ≤
      100 * (r + 1) * (δ + √(δ * (r * norm2 (partitionValue W E) + r * √((r + 1) * n * Real.log p) + r + 1))) := by
  have hsq := ZetaTheory.Full2.dist_sq_tangentCone_le S hW hp hr hpr hn hϖ hf hδ hApproxLeAll h0 hE
  have hhk : norm2 (normalizedThreePointFibreInterp S n ϖ r 0 f E) ≤ norm2 (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) +
      dist (normalizedThreePointFibreInterp S n ϖ r 0 f E) (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) := by
    show dist (normalizedThreePointFibreInterp S n ϖ r 0 f E) 0 ≤ dist (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) 0 +
      dist (normalizedThreePointFibreInterp S n ϖ r 0 f E) (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E)
    linarith [dist_triangle (normalizedThreePointFibreInterp S n ϖ r 0 f E) (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) 0]
  have hConeNormBound : norm2 (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) ≤ 6 * r * √((r + 1) * n * Real.log p) := by
    have h := ZeroEstimates.Cone.norm_cone_sum_le S (A := columnCutoffMonomialTable r f) (fun α => ZetaTheory.IsSaturated2.decreasing_rows_full_profile hf α)
      (ϱ := 6 * (r : ℝ≥0)) ?_ hE
    · simp only [Fintype.card_fin] at h
      push_cast at h
      exact h
    · intro α μ _
      simp only [columnCutoffMonomialTable]
      split_ifs
      · have hCoeffLeSixR : 5 * r + (r - ((α : ℕ) + 0)) - ((α : ℕ) + 0 + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast hCoeffLeSixR
      · positivity
  set d := dist (normalizedThreePointFibreInterp S n ϖ r 0 f E) (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) with hd
  set M := norm2 (ZeroEstimates.Cone.coneSum2 S n (columnCutoffMonomialTable r f) E) with hM
  set normF := norm2 (partitionValue W E) with hFn
  set R := √((r + 1) * n * Real.log p) with hR
  set G := (r : ℝ) * normF + r * R + r + 1 with hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hNormNonneg3 : 0 ≤ normF := MetricCone.normOf_nonneg _
  have hRNonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hdNonneg : 0 ≤ d := dist_nonneg
  have hGNonneg : 0 ≤ G := by positivity
  have ha0 : 0 ≤ 10 * ((r : ℝ) + 1) * δ := by positivity
  set a := 10 * ((r : ℝ) + 1) * δ with ha
  set b := a * (10 * r * normF + 2 * M + (r + 1) * δ) with hb
  have h1 : d ^ 2 ≤ a * d + b := by
    have := mul_le_mul_of_nonneg_left hhk ha0
    nlinarith
  have hs : 10 * r * normF + 2 * M + (r + 1) * δ ≤ 12 * G := by
    have : ((r : ℝ) + 1) * δ ≤ (r : ℝ) + 1 := by nlinarith
    have : 10 * (r : ℝ) * normF ≤ 12 * (r * normF) := by nlinarith [mul_nonneg hr0 hNormNonneg3]
    nlinarith [mul_nonneg hr0 hRNonneg]
  have hbNonneg : 0 ≤ b := by
    have : 0 ≤ M := MetricCone.normOf_nonneg _
    positivity
  have hq : d ≤ a + √b := by
    by_contra hc
    push_neg at hc
    have hSqrtBEstimate := Real.sqrt_nonneg b
    have hSqrtSq := Real.sq_sqrt hbNonneg
    nlinarith [mul_pos (lt_of_le_of_lt (add_nonneg ha0 hSqrtBEstimate) hc) (sub_pos.2 hc),
      mul_nonneg hSqrtBEstimate (sub_nonneg.2 (le_trans (le_add_of_nonneg_left ha0) hc.le))]
  have hb' : b ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := by
    have e1 : b ≤ a * (12 * G) := mul_le_mul_of_nonneg_left hs ha0
    have e2 : 0 ≤ δ * G := mul_nonneg hδ hGNonneg
    have hLinearLeSquare : 120 * ((r : ℝ) + 1) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    calc b ≤ a * (12 * G) := e1
      _ = 120 * ((r : ℝ) + 1) * (δ * G) := by rw [ha]; ring
      _ ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := mul_le_mul_of_nonneg_right hLinearLeSquare e2
  have hSqrtBEstimate : √b ≤ 100 * ((r : ℝ) + 1) * √(δ * G) := by
    calc √b ≤ √((100 * ((r : ℝ) + 1)) ^ 2 * (δ * G)) := Real.sqrt_le_sqrt hb'
      _ = 100 * ((r : ℝ) + 1) * √(δ * G) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have haLeDeltaMul : a ≤ 100 * ((r : ℝ) + 1) * δ := by rw [ha]; nlinarith
  calc d ≤ a + √b := hq
    _ ≤ 100 * ((r : ℝ) + 1) * δ + 100 * ((r : ℝ) + 1) * √(δ * G) := add_le_add haLeDeltaMul hSqrtBEstimate
    _ = 100 * (r + 1) * (δ + √(δ * (r * normF + r * R + r + 1))) := by rw [hG]; ring

end ZetaTheory.Full2.SaturationEstimates
