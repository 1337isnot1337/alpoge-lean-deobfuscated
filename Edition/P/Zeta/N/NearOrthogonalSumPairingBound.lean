/- Reading edition
Bounds the increase in the pairing of a zero-moment element with the ray of a scaled
summand when that summand is replaced by a close approximation to a nearly orthogonal box
sum.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SiteSplitting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_le_of_near_orthogonal_sum (E : ZeroDensityData2 L) (k : ℕ) {w u v u' : E.w.W.M.F} (hw : w.mean2 = 0) (hu : u.mean2 = 0)
    (hWitness : v.mean2 = 0) (hu' : u'.mean2 = 0) {ε : ℝ} (hwn : norm2 w ≤ E.Z) (hNormVLe : norm2 v ≤ E.Z)
    (hTransformEq6 : pairing2 (E.S.reduce2 u) (E.S.reduce2 v) ≤ (E.Z ^ (2 * k + 6))⁻¹) (huv : -ε ≤ pairing2 u v) (hwv : -ε ≤ pairing2 w v)
    (hdist : dist (u ⊞₂ v) u' ≤ ε) (hε : ε ≤ (E.Z ^ (2 * k + 6))⁻¹) (hβ : E.Z ^ (2 * k + 6) ≤ E.g.β) :
    E.S.b w (E.S.nu2 (E.A • u)) ≤ E.S.b w (E.S.nu2 (E.A • u')) + E.g.β * (E.Z ^ k)⁻¹ := by
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold ZeroDensityData2.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have hSmulUFirstMomentZero : (E.A • u).mean2 = 0 := by rw [Filtration2.degree_smul, hu, mul_zero]
  have hSmulVFirstMomentZero : (E.A • v).mean2 = 0 := by rw [Filtration2.degree_smul, hWitness, mul_zero]
  have hSmulUPrimeFirstMomentZero : (E.A • u').mean2 = 0 := by rw [Filtration2.degree_smul, hu', mul_zero]
  have hMeanZero5 : (E.A • u ⊞₂ E.A • v).mean2 = 0 := by rw [Filtration2.degree_box, hSmulUFirstMomentZero, hSmulVFirstMomentZero, add_zero]
  have h1 := ZetaTheory.ImportedHeightTransferSite.b_nu_boxAdd_lower_bound E.S.res hw hSmulUFirstMomentZero hSmulVFirstMomentZero
  have h2 := ZeroEstimates.abs_pairing_image_sub_le E.S.stageFactor hw hw hMeanZero5 hSmulUPrimeFirstMomentZero
  rw [dist_self, zero_mul, add_zero, ← MetricCone.smul_box, MetricCone.dist_smul_smul] at h2
  have hResSmulEq : (E.S.res.restrictValue (E.A • u)).center2 = E.A • E.S.reduce2 u := by
    rw [ZeroEstimates.Field.ReductionData6.reduce_smul, ZeroEstimates.centered_of_first_moment_zero]
    rw [Filtration2.degree_smul, (ZeroEstimates.Field.ReductionData6.degree_reduce _ u).1, hu, mul_zero]
  have hrv : (E.S.res.restrictValue (E.A • v)).center2 = E.A • E.S.reduce2 v := by
    rw [ZeroEstimates.Field.ReductionData6.reduce_smul, ZeroEstimates.centered_of_first_moment_zero]
    rw [Filtration2.degree_smul, (ZeroEstimates.Field.ReductionData6.degree_reduce _ v).1, hWitness, mul_zero]
  rw [hResSmulEq, hrv, MetricCone.inner_smul_smul, MetricCone.inner_smul_smul, MetricCone.inner_smul_right2, MetricCone.normOf_smul, hA] at h1
  rw [hA] at h2
  set a : ℝ := E.g.β * E.Z with ha
  set zPowK : ℝ := E.Z ^ k with hQPowEq
  set zp : ℝ := E.Z ^ (2 * k + 6) with hZPowEq2
  have hOneLeZPowK : 1 ≤ zPowK := one_le_pow₀ (by linarith)
  have hZpFactor : zp = zPowK ^ 2 * E.Z ^ 6 := by
    rw [hZPowEq2, hQPowEq, ← pow_mul, ← pow_add]; ring_nf
  have hZ2 : (32 : ℝ) ≤ E.Z ^ 2 := by
    calc (32 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ E.Z ^ 2 := pow_le_pow_left₀ (by norm_num) hHundredLeZ 2
  have hFourLeZPowFour : (4 : ℝ) ≤ E.Z ^ 4 := by
    calc (4 : ℝ) ≤ 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) hHundredLeZ 4
  have hFourLeZPow : (4 : ℝ) ≤ E.Z ^ 5 := by
    calc (4 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ E.Z ^ 5 := pow_le_pow_left₀ (by norm_num) hHundredLeZ 5
  have hScaledZPowFourLeSixth : 32 * E.Z ^ 4 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hZ2 (pow_pos hZPos 4).le
    calc 32 * E.Z ^ 4 = E.Z ^ 4 * 32 := by ring
      _ ≤ E.Z ^ 4 * E.Z ^ 2 := this
      _ = E.Z ^ 6 := by ring
  have hFourZSqLeZPowSix : 4 * E.Z ^ 2 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hFourLeZPowFour (pow_pos hZPos 2).le
    calc 4 * E.Z ^ 2 = E.Z ^ 2 * 4 := by ring
      _ ≤ E.Z ^ 2 * E.Z ^ 4 := this
      _ = E.Z ^ 6 := by ring
  have hFourZLeZPowSix : 4 * E.Z ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hFourLeZPow hZPos.le
    calc 4 * E.Z = E.Z * 4 := by ring
      _ ≤ E.Z * E.Z ^ 5 := this
      _ = E.Z ^ 6 := by ring
  have hMulLe23 := mul_le_mul_of_nonneg_right hOneLeZPowK (pow_pos hZPos 6).le
  have hZpPos : 0 < zp := by positivity
  have hInvZpPos : 0 < zp⁻¹ := inv_pos.2 hZpPos
  have hOneLeBeta : 1 ≤ E.g.β * zp⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hZpPos]; linarith
  have hε0 : -ε ≤ ε := by
    have := dist_nonneg (x := u ⊞₂ v) (y := u'); linarith
  have hNormW : 0 ≤ norm2 w := MetricCone.normOf_nonneg w
  have hNormV2 : 0 ≤ norm2 v := MetricCone.normOf_nonneg v
  have ha0 : 0 < a := by positivity
  set D := 2 * (a * a * pairing2 (E.S.reduce2 u) (E.S.reduce2 v) - a * a * pairing2 u v + 2 * (a * norm2 v)) with hD
  have hD1 : D ≤ 4 * (a * a) * zp⁻¹ + 4 * a * E.Z := by
    have e1 : a * a * pairing2 (E.S.reduce2 u) (E.S.reduce2 v) ≤ a * a * zp⁻¹ := mul_le_mul_of_nonneg_left hTransformEq6 (by positivity)
    have e2 : -(a * a * pairing2 u v) ≤ a * a * zp⁻¹ := by
      have := mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ a * a)
      nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ a * a)]
    have hScaledNormVLe : a * norm2 v ≤ a * E.Z := mul_le_mul_of_nonneg_left hNormVLe ha0.le
    linarith
  have hZSqDBound : E.Z ^ 2 * D ≤ 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by
    have hFourAZBound : 4 * a * E.Z ≤ 4 * (a * a) * zp⁻¹ := by
      have : a * E.Z ≤ a * E.Z * (E.g.β * zp⁻¹) := le_mul_of_one_le_right (by positivity) hOneLeBeta
      have hAZBetaInvEq : a * E.Z * (E.g.β * zp⁻¹) = a * a * zp⁻¹ := by rw [ha]; ring
      linarith
    have := mul_le_mul_of_nonneg_left (hD1.trans (by linarith : 4 * (a * a) * zp⁻¹ + 4 * a * E.Z ≤
      8 * (a * a) * zp⁻¹)) (sq_nonneg E.Z)
    calc E.Z ^ 2 * D ≤ E.Z ^ 2 * (8 * (a * a) * zp⁻¹) := this
      _ = 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by rw [ha]; ring
  have hsq : norm2 w * Real.sqrt D ≤ E.g.β * zPowK⁻¹ / 2 := by
    have hY : 0 ≤ E.g.β * zPowK⁻¹ / 2 := by positivity
    have hNormSqrtBound : norm2 w * Real.sqrt D ≤ Real.sqrt (E.Z ^ 2 * D) := by
      rcases le_or_gt D 0 with hD0 | hD0
      · rw [Real.sqrt_eq_zero_of_nonpos hD0, mul_zero]; exact Real.sqrt_nonneg _
      · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hZPos.le]
        exact mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _)
    refine hNormSqrtBound.trans ?_
    rw [show E.g.β * zPowK⁻¹ / 2 = Real.sqrt ((E.g.β * zPowK⁻¹ / 2) ^ 2) from (Real.sqrt_sq hY).symm]
    refine Real.sqrt_le_sqrt (hZSqDBound.trans ?_)
    rw [hZpFactor]
    have hQPos6 : 0 < zPowK := by linarith
    rw [div_pow, mul_pow, inv_pow, mul_inv]
    rw [show 8 * E.g.β ^ 2 * E.Z ^ 4 * ((zPowK ^ 2)⁻¹ * (E.Z ^ 6)⁻¹) = E.g.β ^ 2 * (zPowK ^ 2)⁻¹ * (8 * E.Z ^ 4 / E.Z ^ 6) by
      field_simp]
    rw [show E.g.β ^ 2 * (zPowK ^ 2)⁻¹ / 2 ^ 2 = E.g.β ^ 2 * (zPowK ^ 2)⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hAEpsilonBound : a * ε ≤ E.g.β * zPowK⁻¹ / 4 := by
    have : a * ε ≤ a * zp⁻¹ := mul_le_mul_of_nonneg_left hε ha0.le
    refine this.trans ?_
    rw [ha, hZpFactor]
    have hQPos6 : 0 < zPowK := by linarith
    rw [show E.g.β * E.Z * (zPowK ^ 2 * E.Z ^ 6)⁻¹ = E.g.β * zPowK⁻¹ * (E.Z / (zPowK * E.Z ^ 6)) by field_simp]
    rw [show E.g.β * zPowK⁻¹ / 4 = E.g.β * zPowK⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hScaledNormDistBound : norm2 w * (a * dist (u ⊞₂ v) u') ≤ E.g.β * zPowK⁻¹ / 4 := by
    have : norm2 w * (a * dist (u ⊞₂ v) u') ≤ E.Z * (a * zp⁻¹) :=
      mul_le_mul hwn (mul_le_mul_of_nonneg_left (hdist.trans hε) ha0.le) (by positivity) hZPos.le
    refine this.trans ?_
    rw [ha, hZpFactor]
    have hQPos6 : 0 < zPowK := by linarith
    rw [show E.Z * (E.g.β * E.Z * (zPowK ^ 2 * E.Z ^ 6)⁻¹) = E.g.β * zPowK⁻¹ * (E.Z ^ 2 / (zPowK * E.Z ^ 6)) by
      field_simp]
    rw [show E.g.β * zPowK⁻¹ / 4 = E.g.β * zPowK⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hNegScaledPairingLe : -(a * pairing2 w v) ≤ a * ε := by
    have := mul_le_mul_of_nonneg_left hwv ha0.le
    linarith only [this]
  have hPairingDiffBound : E.S.b w (E.S.nu2 (E.A • u)) + a * pairing2 w v - norm2 w * Real.sqrt D ≤
      E.S.b w (E.S.nu2 (E.A • (u ⊞₂ v))) := by
    rw [MetricCone.smul_box]; exact h1
  have h2' : E.S.b w (E.S.nu2 (E.A • (u ⊞₂ v))) - E.S.b w (E.S.nu2 (E.A • u')) ≤
      norm2 w * (a * dist (u ⊞₂ v) u') := (abs_sub_le_iff.1 h2).1
  linarith only [hPairingDiffBound, h2', hsq, hAEpsilonBound, hScaledNormDistBound, hNegScaledPairingLe]

end ZetaTheory.ZeroDensityData2.SiteSplitting

end
