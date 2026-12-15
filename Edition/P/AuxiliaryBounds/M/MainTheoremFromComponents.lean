/- Reading edition
Combines the plateau approximation, the single-layer κ bound and further component
hypotheses to derive the main conclusion for the number field.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.I.IteratedRampDefectBound
public import P.AuxiliaryBounds.G.GaloisSingleLayerStatement
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.K.KappaSingleLayerBound
public import P.AuxiliaryBounds.K.KappaVanishingWeightTiling
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.K.KappaVanishingTileBounds
public import P.AuxiliaryBounds.A.AdmissibleScaleParameters
public import P.AuxiliaryBounds.S.ScaledDensityAndQuarticKernelBounds
public import P.AuxiliaryBounds.R.RegimeParameterConsequences
public import P.AuxiliaryBounds.H.HarmonicBalanceAndApproximationTransport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem quantitative_bound_of_three_estimates (hL : IntervalProfileApproximation L) (hP : DepthOnePlateauApproximation L) (hR : ParameterizedProfileApproximation L) : InductiveDepthStep L := by
  obtain ⟨boundA, hBoundASpec, hA⟩ := ZeroEstimates.Field.Quantitative2.exists_kappa_single_layer_bound L hP
  obtain ⟨boundB, hBoundBSpec, hBControl⟩ := ZeroEstimates.Field.Quantitative2.exists_kappa_vanishing_weight_bound L hL hP hR
  have hκ : 10 ≤ max boundA boundB := le_trans hBoundASpec (le_max_left _ _)
  obtain ⟨c, c', hc, hcPrimeSpec⟩ := exists_admissible_scale_parameters (max boundA boundB) hκ
  have hScaledMaxPos : 0 < (c' + 1) * max boundA boundB := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hcPrimeLeScaledMax : c' ≤ (c' + 1) * max boundA boundB :=
    le_trans (by omega : c' ≤ (c' + 1) * 1) (Nat.mul_le_mul_left _ (by omega))
  refine ⟨c, (c' + 1) * max boundA boundB, by omega, ?_⟩
  intro w m ℓ sc sc₁ g Lp hScaledMaxLeM hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ hScaleAux hYSpec hLoBound hLimitHyp hParamLeEll hLogY hEllLeM hParamCond hη
    vr j₀ wd M a hThreeLeW htop hT
  obtain ⟨hBalanceScaled, -, hLimitAux, -⟩ := hLimitHyp
  have hOneLeMNat : 1 ≤ m := le_trans hScaledMaxPos hScaledMaxLeM
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hOneLeMNat
  have hmPowLeScaledPow : (m : ℝ) ^ c' ≤ (m : ℝ) ^ ((c' + 1) * max boundA boundB) := pow_le_pow_right₀ hm1 hcPrimeLeScaledMax
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hBalance : ScalingGridBounds c' sc g := ScalingGridBounds.mono hcPrimeLeScaledMax hBalanceScaled
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hBalance.2.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hmono : ∀ y x : ℝ, 0 ≤ x → y * (g.β * sc.T) ^ ((c' + 1) * max boundA boundB) ≤ x →
      y * (g.β * sc.T) ^ c' ≤ x := by
    intro y x hx hyx
    rcases le_or_gt y 0 with hy | hy
    · nlinarith [pow_nonneg (le_trans zero_le_one hOneLeBetaMulT) c']
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulT hcPrimeLeScaledMax) hy.le).trans hyx
  have hcPrimeLeM : c' ≤ m := hcPrimeLeScaledMax.trans hScaledMaxLeM
  have hEtaLeInvMPow : g.η ≤ ((m : ℝ) ^ c')⁻¹ := hη.trans (inv_anti₀ (by positivity) hmPowLeScaledPow)
  have hmPowLeVr : (m : ℝ) ^ c' ≤ vr := hmPowLeScaledPow.trans hThreeLeW
  have hT' : (m : ℝ) ^ c' ≤ sc.T := hmPowLeScaledPow.trans hT
  obtain ⟨h, k, S, G, hParams, hSBound, hτ, he, hBoundSmall, hBoundLarge⟩ :=
    hcPrimeSpec m ℓ sc g Lp hcPrimeLeM hℓ hn hLoBound hBalance hLogY hEllLeM hParamCond hEtaLeInvMPow hmPowLeVr htop hT'
  change RegimeParams (max boundA boundB) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd at hParams
  have hS1 : (1 : ℝ) ≤ S := hParams.one_le_S2
  have hSK : S ^ max boundA boundB ≤ sc.T ^ ((c' + 1) * max boundA boundB) := by
    calc S ^ max boundA boundB ≤ (S ^ 3) ^ max boundA boundB :=
          pow_le_pow_left₀ (by linarith) (le_self_pow₀ hS1 (by norm_num)) _
      _ ≤ ((m : ℝ) ^ c') ^ max boundA boundB := pow_le_pow_left₀ (by positivity) hSBound _
      _ = (m : ℝ) ^ (c' * max boundA boundB) := by rw [← pow_mul]
      _ ≤ (m : ℝ) ^ ((c' + 1) * max boundA boundB) := pow_le_pow_right₀ hm1 (Nat.mul_le_mul_right _ (by omega))
      _ ≤ sc.T := hT
      _ ≤ sc.T ^ ((c' + 1) * max boundA boundB) := le_self_pow₀ hOneLeT hScaledMaxPos.ne'
  have hMaxParamSpec : w.FieldRegimeParams (max boundA boundB) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd :=
    ⟨hParams, Setup2.HasVanishingLift.mono w (inv_anti₀ (pow_pos (by linarith) _) hSK) hLimitAux, hParamLeEll⟩
  have hBoundAMax := hMaxParamSpec.mono hBoundASpec (le_max_left _ _)
  have hBoundBMax := hMaxParamSpec.mono hBoundBSpec (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := hBalance.2.2.2.2.2.2.1
  have hYLeFourFloorLo : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := hLoBound.trans_eq (congrArg (fun t => 4 * t) hlo)
  have hmLarge := hParams.m_ge_million
  have hTwoLeM : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) hmLarge
    exact_mod_cast this
  have hParamAux := hParams.wd_pos
  have hmRealPos : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmLarge
  have hmSqWdPos : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have hmWdPos : 0 < (m : ℝ) * wd := by positivity
  have hj := RegimeParams.levelScale_pos g Lp
  have hcAux := hParams.hBaseBound9
  have hTwoLeC : 2 ≤ c := by omega
  have hEllScaleSpec : IsLocalizedCutoff (1 / 20) (smoothBump (200 * ℓ) (1 / 20)) :=
    iteratedBump_isRadialMollifier (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η) := by
    have := hParams.top_le; linarith
  obtain ⟨iA, indexAux, hE⟩ := mollified_height_bound (A := 2 ^ h) (m := m) (j₀ := g.scaledLevel2 Lp)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) hEllScaleSpec g Nat.one_le_two_pow hTwoLeM hj hParams.eight_levelScale_le_m_wd
    hParams.eight_m_wd_le_m_sq_wd hParams.beta_le_levelScale_third hK hParams.etaLe2
  have hIndexSpec : AdmissibleLayerIndices g Lp m h ℓ wd iA indexAux := hE
  have hTop := hParams.endpoints_data hIndexSpec.1
  set A := 2 ^ h with hAEq5
  set rr : ℕ → ℝ := fun α => g.β * Real.exp (indexAux α * g.η) / ((m : ℝ) ^ 2 * wd) with hrSq
  simp only [M, a]
  have hARealNonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans hcAux (le_self_pow₀ (by linarith) (by omega))
  have hsr : ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 = ∑ α : Fin A, (A : ℝ) * rr α :=
    (sum_finProd_eq (fun p => rr p.1)).trans (by simp)
  have hcard : ((A * A : ℕ) : ℝ) = ∑ _α : Fin A, (A : ℝ) := by simp
  refine ⟨A * A, fun x => rr (finProdFinEquiv.symm x).1, fun x => (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x => iA (finProdFinEquiv.symm x).1, fun x => indexAux (finProdFinEquiv.symm x).1,
    fun x => depthRatio m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, scaledDensity m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAEq5]; positivity
  · exact hParams.card_sq_le_S_cube.trans (hSBound.trans hmPowLeScaledPow)
  · have hk := (scaledDensity_bounds hTop).1
    have hParamOfTwoLeC := hParams.log_m_le_ell_pow hTwoLeC
    have hlm : 0 < Real.log m := Real.log_pos (by linarith)
    calc (m : ℝ) / ℓ ^ c ≤ m / (2000 * Real.log m) :=
          div_le_div_of_nonneg_left hmRealPos.le (by positivity) hParamOfTwoLeC
      _ ≤ scaledDensity m := hk
  · exact (scaledDensity_bounds hTop).2
  · intro x
    obtain ⟨hr1, hRadiusBound8⟩ := hTop.hRadiusMem _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, hRadiusBound8, ?_, hTop.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [tower_apply_zero hTop (finProdFinEquiv.symm x).1.isLt]
    exact initialLevel_le_two_mul_m hTop _ (finProdFinEquiv.symm x).2.isLt
  · intro x
    exact hTop.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · intro x i h1 h2
    exact steps_eq_one_on_middle hTop (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := hTop.tiles _ (finProdFinEquiv.symm x).1.isLt
    show truncatedGridLevel g Lp m A k wd (rr (finProdFinEquiv.symm x).1) (indexAux (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold truncatedGridLevel
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := hIndexSpec.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := exp_eta_le g
    have hThirtyLeCReal : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left hThirtyLeCReal hmWdPos.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right hThirtyLeCReal hmWdPos.le
      linarith
  · intro x
    exact measurable_depthRatio hTop _ _
  · intro x μ hμ
    have hμ' : g.scaledLevel2 Lp ≤ μ := hμ
    obtain ⟨h1, h2⟩ := depthRatio_bounds hTop (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hmWdPos.le hc1) hμp.le
  · intro x μ μ' hμ hμμ'
    exact depthRatio_mono_up_to_ten hTop (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ μ' hμ hμμ'
    exact mul_depthRatio_mono hTop (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ hμ hμ'
    exact depthRatio_le_tower_weight hTop (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμ'
  · intro μ hμ
    have hμ' : 2 * g.scaledLevel2 Lp ≤ μ := hμ
    constructor
    · have key : ∀ α : Fin A, (A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) - 200 * A ≤
          ∑ a : Fin A, rr α * depthRatio m A wd (rr α) a (rr α * μ) := by
        intro α
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => depthRatio m A wd (rr α) a (rr α * μ))]
        have h1 := lower_sum_estimate hTop α.isLt hμ'
        obtain ⟨hr1, hRadiusBound8⟩ := hTop.hRadiusMem _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right hRadiusBound8 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * scaledDensity m * quarticKernel (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * scaledDensity m * quarticKernel (μ / wd) - ((A * A : ℕ) : ℝ) * ℓ ^ c
          ≤ ∑ α : Fin A, ((A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) - 200 * A) := by
            rw [hsr, hcard, e1, e2, Finset.sum_sub_distrib]
            exact sub_le_sub le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hARealNonneg])
        _ ≤ ∑ α : Fin A, ∑ a : Fin A, rr α * depthRatio m A wd (rr α) a (rr α * μ) :=
            Finset.sum_le_sum fun α _ => key α
        _ = ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * depthRatio m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (rr (finProdFinEquiv.symm x).1 * μ) :=
            (sum_finProd_eq (fun p => rr p.1 * depthRatio m A wd (rr p.1) p.2 (rr p.1 * μ))).symm
    · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * (tilingTower hTop α a α.isLt).depthProfile (rr α * μ) ≤
          (A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) + 200 * A := by
        intro α
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => (tilingTower hTop α a α.isLt).depthProfile (rr α * μ))]
        have h1 := upper_sum_estimate hTop α.isLt hμ'
        obtain ⟨hr1, hRadiusBound8⟩ := hTop.hRadiusMem _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right hRadiusBound8 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * scaledDensity m * quarticKernel (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).depthProfile (rr (finProdFinEquiv.symm x).1 * μ)
          = ∑ α : Fin A, ∑ a : Fin A, rr α * (tilingTower hTop α a α.isLt).depthProfile (rr α * μ) :=
            sum_finProd_eq (fun p => rr p.1 * (tilingTower hTop p.1 p.2 p.1.isLt).depthProfile (rr p.1 * μ))
        _ ≤ ∑ α : Fin A, ((A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) + 200 * A) :=
            Finset.sum_le_sum fun α _ => key α
        _ ≤ (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * scaledDensity m * quarticKernel (μ / wd) + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
            rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
            exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hARealNonneg])
  · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * ((tilingTower hTop α a α.isLt).n : ℝ) ≤
        4 * ((A : ℝ) * rr α) * scaledDensity m + 200 * A := by
      intro α
      rw [← Finset.mul_sum]
      have hn' : ∀ a : Fin A, ((tilingTower hTop α a α.isLt).n : ℝ) = initialLevel m A k a := fun a => by
        rw [tower_apply_zero hTop]
      simp only [hn']
      rw [Fin.sum_univ_eq_sum_range (fun a => (initialLevel m A k a : ℝ))]
      have h1 := sum_level_counts_le hTop
      obtain ⟨hr1, hRadiusBound8⟩ := hTop.hRadiusMem _ α.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
      have h3 := mul_le_mul_of_nonneg_right hRadiusBound8 (by linarith : (0 : ℝ) ≤ 100 * A)
      linarith only [h2, h3]
    have e1 : 4 * (∑ α : Fin A, (A : ℝ) * rr α) * scaledDensity m =
        ∑ α : Fin A, 4 * ((A : ℝ) * rr α) * scaledDensity m := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
    calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * ((tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n : ℝ)
        = ∑ α : Fin A, ∑ a : Fin A, rr α * ((tilingTower hTop α a α.isLt).n : ℝ) :=
          sum_finProd_eq (fun p => rr p.1 * ((tilingTower hTop p.1 p.2 p.1.isLt).n : ℝ))
      _ ≤ ∑ α : Fin A, (4 * ((A : ℝ) * rr α) * scaledDensity m + 200 * A) :=
          Finset.sum_le_sum fun α _ => key α
      _ ≤ 4 * (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * scaledDensity m + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
          rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hARealNonneg])
  · intro base hBLe hBaseAux _ primeFamily hQLe hLogQBaseLe hgq weights JB
    have hMonoQLe := hmono _ _ (Nat.cast_nonneg _) hQLe
    have hParamBound := hParams.one_le_four_m_sq_wd_S
    have hBoundAOfMax := pow_ell_bound hcAux (le_max_left boundA boundB) hκ hc
    have hBoundBOfMax := pow_ell_bound hcAux (le_max_right boundA boundB) hκ hc
    constructor
    · have hEventually17 : ∀ x : Fin (A * A), IsAdmissibleModulus boundA sc.ω m ℓ S wd 1 (primeFamily (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) := by
        intro x
        obtain ⟨h1, h2, -⟩ := hgq x
        refine (hBoundLarge _ (by exact_mod_cast hmono _ _ (by positivity) h1) ?_).mono (le_max_left _ _) hParamBound
        have h2' : ((primeFamily (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) ≤ hBaseAux := by exact_mod_cast h2
        exact (Real.log_le_log (by positivity) h2').trans hLogQBaseLe
      have hExpLePrimeFamily : ∀ x : Fin (A * A), Real.exp ((200 * ℓ) ^ (boundA + 3)) ≤ ((primeFamily (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) := by
        intro x
        obtain ⟨-, -, h3⟩ := hgq x
        have : (200 * ℓ) ^ (boundA + 3) ≤ ℓ ^ c := by
          have := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (boundA + 3); linarith
        push_cast
        exact (Real.exp_le_exp.2 this).trans h3
      have hSameSecondCoord : ∀ x x' : Fin (A * A), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm x').2 →
          primeFamily (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 = primeFamily (tilingTower hTop (finProdFinEquiv.symm x').1 (finProdFinEquiv.symm x').2 (finProdFinEquiv.symm x').1.isLt).n + 1 := by
        intro x x' hxx'
        rw [tower_apply_zero hTop, tower_apply_zero hTop, hxx']
      have hPa := hA w sc.ω base g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA indexAux finProdFinEquiv.symm
        (fun x => primeFamily (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) hBoundAMax hIndexSpec hω₁ hn₁ (hScaleAux.trans hlo) (by rw [hYSpec]; exact hYLeFourFloorLo)
        (by rw [hT₁]; exact hSBound.trans hT') (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he) hEventually17 hExpLePrimeFamily hSameSecondCoord weights
      intro X hX
      refine Setup2.PathApproximation.mono (w := w) (hPa X hX) (hSBound.trans hmPowLeScaledPow) ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← hTop.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        calc ((A * A : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (boundA + 3)
            = ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ (boundA + 3)) := by ring
          _ ≤ ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * ℓ ^ c :=
            mul_le_mul_of_nonneg_left hBoundAOfMax (mul_nonneg (Nat.cast_nonneg _) hmSqWdPos.le)
    · have hEventually17 := (hBoundSmall hBaseAux hMonoQLe hLogQBaseLe).mono (le_max_right _ _) hParamBound
      have hPb := hBControl w sc.ω hBLe g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA indexAux rr hTop finProdFinEquiv.symm hBaseAux hBoundBMax hIndexSpec
        rfl hn hlo hYLeFourFloorLo (hSBound.trans hT') hτ he hEventually17 JB
      intro X hX
      refine Setup2.PathApproximation.mono (w := w) (hPb X hX) (hSBound.trans hmPowLeScaledPow) ?_ le_rfl
      rw [Fintype.card_fin]
      have hCardMWdNonneg : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      have hp0 := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (boundB + 3)
      calc ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (200 * ℓ) ^ (boundB + 3)
          ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (4 * (200 * ℓ) ^ (boundB + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) hCardMWdNonneg
        _ ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * ℓ ^ c := mul_le_mul_of_nonneg_left hBoundBOfMax hCardMWdNonneg

end ZeroEstimates.Field.Quantitative2
