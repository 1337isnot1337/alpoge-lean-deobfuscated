/- Reading edition
Bounds a cap coordinate’s squared norm and compares the Gram pairing of two separated cap
coordinates with a reduced model pairing up to an explicit error.
-/

module
public import P.ZeroEstimates.P.PairedSphereCapConditions
public import P.ZeroEstimates.S.SphereCapNumericalErrorBounds
public import P.ZeroEstimates.L.LocalPairingIncrementBound
public import P.ZeroEstimates.P.ProjectivePairingSwapEstimate
public import P.ZeroEstimates.R.ReductionOfOppositeFiltrations
public import P.ZeroEstimates.P.PowerDecayAndLogarithmEstimates
public import P.ZeroEstimates.C.CombinedSphereCapErrorBound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Slots

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (S : PairedCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p)

theorem log_house_le_T_sq (v : C) :
    Real.log (1 + NumberField.house ((S.D.ul v : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
  PowerDecayEstimates.log_one_add_le_sq_of_le_pow2 (by rw [S.T_eq]; exact PowerDecayEstimates.hundred_le_T S.cardBound_ge_hundred) (NumberField.house_nonneg _)
    (S.D.houseBound3 v)

theorem normSq_coord_le_base_add : norm2 S.D.projectiveFiltration ^ 2 ≤ S.hPhiControl + S.cardBound ^ (-200 : ℤ) := by
  obtain ⟨V₀, hLoc20, hpr, hVProp8⟩ := S.zeroWitness S.D.c₀
  have h1 := S.D.normSq_coord_le_of_good (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (log_house_le_T_sq S S.D.c₀) V₀ hLoc20 hpr _ hVProp8
  have h2 := PowerDecayEstimates.add_one_mul_neg_eight_le_neg_two_hundred S.cardBound_ge_hundred (normOf_nonneg _) S.norm_sq_pulled_le
  rw [S.T_eq] at h1
  simp only [PairedCapData.hPhiControl, PairedCapData.Φ]
  linarith

end Slots

namespace PairedCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (S : PairedCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p)

theorem satisfies_cap_bounds_of_le (hτ : S.E.transfer16.τ = S.D.transfer16.τ) (loNN HI : ℝ≥0) (hLoCoe3 : (loNN : ℝ) ≤ S.D.lo)
    (hLoUpper2 : (loNN : ℝ) ≤ g.β * S.cardBound ^ 2) (hOneLeHI : 1 ≤ HI) (hHiLe7 : S.D.hi ≤ HI)
    (hHILe2 : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.SatisfiesCapBounds S.D.projectiveFiltration loNN HI S.D.baseAndLeftWeightMass S.D.hDigitSumMem := by
  have hβ := g.betaPos
  have hT := S.cardBound_ge_hundred
  have hTPos4 : 0 < S.cardBound := by linarith
  have hModelEq : ∀ v, S.E.point2 v = S.D.point2 v := by
    intro v; simp only [SphereCapData.point2, hτ, S.hCoeffEq23]
  have hShiftedEq : ∀ v, S.E.shiftedX v = S.D.shiftedX v := by
    intro v; simp only [SphereCapData.shiftedX, S.X_eq, S.hCoeffEq23, S.dataEq]
  have ho : S.D.o ≤ S.capRadius := by
    simp only [SphereCapData.o, PairedCapData.capRadius]; rw [S.T_eq]; exact PowerDecayEstimates.scaled_neg_pow_le_neg_pow hT hβ.le
  have hONonneg : 0 ≤ S.D.o := by simp only [SphereCapData.o]; have := sc.T; positivity
  unfold PairedCapData.SatisfiesCapBounds
  refine ⟨S.D.hasFiniteDegree, Slots.normSq_coord_le_base_add S, ?_, ?_, ?_, ?_⟩
  · have h1 := S.D.tail_moment_le_pairing_infty_sub_degree HI hOneLeHI hHiLe7 hHILe2
    rw [S.dataEq]
    refine le_trans ?_ h1
    linarith
  · intro v
    have h1 := S.D.localPairing_root_lower v loNN hLoCoe3
    rw [hModelEq v, hShiftedEq v, S.degree_eq]
    refine le_trans ?_ h1
    linarith
  · intro v
    obtain ⟨V₀, hLoc20, hpr, hVProp8⟩ := S.zeroWitness v
    have hScaleEq : ((S.δ * loNN : ℝ≥0) : ℝ) = S.cardBound ^ (-40 : ℤ) * loNN := by
      simp only [PairedCapData.δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg hTPos4.le _)]
    have hScaleLeBeta : ((S.δ * loNN : ℝ≥0) : ℝ) ≤ g.β := by
      rw [hScaleEq]; exact PowerDecayEstimates.neg_forty_mul_le_beta hT hβ.le loNN.2 hLoUpper2
    have hScaleLeActivity : ((S.δ * loNN : ℝ≥0) : ℝ) ≤ S.D.transfer16.betaScale2 := by rw [S.sizeBound4]; exact hScaleLeBeta
    have h1 := S.D.localPairing_lower_of_good (S.D.ul v) (S.D.off v) (Slots.log_house_le_T_sq S v) v rfl V₀ hLoc20 hpr _ hVProp8 (S.δ * loNN) hScaleLeActivity
    rw [hModelEq v]
    refine le_trans ?_ h1
    rw [S.reduced_first_norm_eq_base v, S.T_eq]
    have h2 := PowerDecayEstimates.weighted_tail_le_beta_mul_neg_pow hT (NNReal.coe_nonneg _) hScaleLeBeta (normOf_nonneg _) S.norm_sq_pulled_le
    simp only [PairedCapData.hPhiControl, PairedCapData.Φ, PairedCapData.capRadius]
    linarith
  · have h1 := S.D.gram_coord_lower_bound S.B S.hB
    have hHINonneg : (0 : ℝ) ≤ HI := HI.2
    have hpos : 0 < g.β * sc.T ^ 2 := by
      have : 0 < sc.T := by rw [S.T_eq]; positivity
      positivity
    have h2 : (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ S.D.o := by
      calc (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ (g.β * sc.T ^ 2) * (S.D.o / (g.β * sc.T ^ 2)) :=
            mul_le_mul_of_nonneg_right hHILe2 (div_nonneg hONonneg hpos.le)
        _ = S.D.o := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 hHINonneg
    linarith

set_option maxHeartbeats 800000 in
theorem gram_coord_le_reduce_add (hτ : S.E.transfer16.τ = S.D.transfer16.τ) (hη : S.cardBound⁻¹ ≤ g.η) (hEtaLe : g.η ≤ 1)
    (hθ : S.D.hi ≤ Real.exp (-g.η) * S.E.lo) (hThetaLeOne : 1 ≤ Real.exp (-g.η) * S.E.lo)
    (hELoLe : S.E.lo ≤ g.β * S.cardBound ^ 3) :
    pairing2 S.E.projectiveFiltration S.D.projectiveFiltration ≤ pairing2 (S.Φ S.D.c₀) (w.restrictValue p S.u') + S.cardBound ^ (-31 : ℤ) := by
  have hβ := g.betaPos
  have hT := S.cardBound_ge_hundred
  have hTPos4 : 0 < S.cardBound := by linarith
  have hEtaPos : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr hTPos4) hη
  have hLoNonneg : 0 ≤ S.E.lo := le_trans hβ.le S.E.lamLower
  have hExpNegEtaPos : 0 < Real.exp (-g.η) := Real.exp_pos _
  have hExpNegLt : Real.exp (-g.η) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero] at h
  obtain ⟨θ, hThetaCoe⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, hExpNegEtaPos.le⟩, rfl⟩
  obtain ⟨loNN2, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = S.E.lo := ⟨⟨_, hLoNonneg⟩, rfl⟩
  obtain ⟨betaScale, hBetaScale⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hβ.le⟩, rfl⟩
  have hThetaPos : 0 < θ := by rw [← NNReal.coe_pos, hThetaCoe]; exact hExpNegEtaPos
  have hThetaLtOne : θ < 1 := by rw [← NNReal.coe_lt_coe, hThetaCoe, NNReal.coe_one]; exact hExpNegLt
  have hOneSubPos : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt hThetaLtOne
  have hBetaScalePos : 0 < betaScale := by rw [← NNReal.coe_pos, hBetaScale]; exact hβ
  obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * loNN2 := ⟨_, rfl⟩
  obtain ⟨ε, hEps⟩ : ∃ ε : ℝ≥0, ε = (1 - θ) * betaScale := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hEps]; exact mul_pos hOneSubPos hBetaScalePos
  have hc : ε / (1 - θ) = betaScale := by rw [hEps, mul_div_cancel_left₀ _ hOneSubPos.ne']
  have hEpsilonCoe : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
    rw [hEps, NNReal.coe_mul, NNReal.coe_sub hThetaLtOne.le, NNReal.coe_one, hThetaCoe, hBetaScale]
  have htc : (t : ℝ) = Real.exp (-g.η) * S.E.lo := by rw [htd, NNReal.coe_mul, hThetaCoe, hloc]
  have hTNonneg : (0 : ℝ) ≤ t := t.2
  have hTLeLo : (t : ℝ) ≤ S.E.lo := by rw [htc]; nlinarith
  have htT : (t : ℝ) ≤ g.β * S.cardBound ^ 3 := hTLeLo.trans hELoLe
  have hBetaPowLe : g.β * S.cardBound ^ 3 ≤ g.β * sc.T ^ 2 := by
    rw [S.T_eq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hβ.le
  obtain ⟨F, hF⟩ : ∃ F, F = S.D.stepFiber S.D.Y := ⟨_, rfl⟩
  obtain ⟨y, hY⟩ : ∃ y, y = w.restrictValue p S.u' := ⟨_, rfl⟩
  have hEF : S.E.stepFiber S.E.Y = F := by rw [hF, S.dataEq]
  have hOr := S.exists_threshold_order_infty_le
  obtain ⟨Or, hOr2⟩ : ∃ Or, Or = S.E.thetaError (6 * S.E.hThirdOpposite * √sc.T) := ⟨_, rfl⟩
  rw [← hOr2] at hOr
  have hKNonneg : (0 : ℝ) ≤ S.E.cur.k := Nat.cast_nonneg _
  have hActivityGe := S.E.transfer16.betaLower
  have hActivityPos : 0 < S.E.transfer16.betaScale2 := lt_of_lt_of_le hβ hActivityGe
  have hTPos : 0 < sc.T := by rw [S.T_eq]; positivity
  have hOrNonneg : 0 ≤ Or := by
    rw [hOr2]; simp only [SphereCapData.thetaError, SphereCapData.hThirdOpposite]; positivity
  have hSProp := S.hErrorNonneg20
  have hny := normOf_nonneg y
  have hOEq : S.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
  have hThirdOppE : S.E.hThirdOpposite = 4 * sc.T ^ (-9 : ℤ) := rfl
  have hThirdOppD : S.D.hThirdOpposite = 4 * sc.T ^ (-9 : ℤ) := rfl
  obtain ⟨localErr, hLocalErr⟩ : ∃ localErr : ℝ, localErr = 20 * g.β * sc.T ^ (-20 : ℤ) + Or / (S.E.cur.k * S.E.transfer16.betaScale2) +
      S.E.lo * S.tolerance2 + g.β * (norm2 y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (S.E.cur.k * S.E.transfer16.betaScale2 ^ 2) := ⟨_, rfl⟩
  have hOrBound := S.E.pairing_coord_lower_bound hOr loNN2 hloc.le
  rw [hEF] at hOrBound
  have hSmulEq : θ⁻¹ • (t • F) = loNN2 • F := by rw [smul_smul, htd, inv_mul_cancel_left₀ hThetaPos.ne']
  have hg1 : (t : ℝ) * (S.E.baseWeightMass + S.tolerance2) / θ - localErr ≤ ProjectiveFiltration.localPairing OnePoint.infty (θ⁻¹ • (t • F)) S.E.projectiveFiltration := by
    rw [hSmulEq]
    refine le_trans ?_ hOrBound
    have hThetaNe : (θ : ℝ) ≠ 0 := by rw [hThetaCoe]; exact hExpNegEtaPos.ne'
    have e1 : (t : ℝ) * (S.E.baseWeightMass + S.tolerance2) / θ = loNN2 * (S.E.baseWeightMass + S.tolerance2) := by
      rw [htd, NNReal.coe_mul]; field_simp
    rw [e1, hloc]
    have : 0 ≤ g.β * (norm2 y + 1) * sc.T ^ (-8 : ℤ) := by positivity
    have : 0 ≤ g.β * Or / (S.E.cur.k * S.E.transfer16.betaScale2 ^ 2) := by positivity
    rw [hLocalErr, ← hOEq]
    nlinarith
  have hScaledBound := S.E.pairing_point_lower_bound hOr S.u' S.offset12 (ε / (1 - θ)) (by rw [hc, hBetaScale]; exact hActivityGe)
  rw [← hY] at hScaledBound
  have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm2 y ^ 2 - localErr ≤
      ProjectiveFiltration.localPairing OnePoint.infty ((ε / (1 - θ)) • y) S.E.projectiveFiltration := by
    refine le_trans ?_ hScaledBound
    have hcc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = g.β := by rw [hc, hBetaScale]
    rw [hcc]
    have : 0 ≤ 20 * g.β * sc.T ^ (-20 : ℤ) := by positivity
    have : 0 ≤ Or / (S.E.cur.k * S.E.transfer16.betaScale2) := by positivity
    have : 0 ≤ S.E.lo * S.tolerance2 := mul_nonneg hLoNonneg hSProp
    rw [hLocalErr]
    linarith
  have hg3 : pairing2 (t • F) y ≤ (t : ℝ) * (S.E.baseWeightMass + S.tolerance2) := by
    rw [inner_smul_left2, inner_comm, hY, hF]
    exact mul_le_mul_of_nonneg_left S.gram_updated_le_baseMoment hTNonneg
  have hUBound := S.E.dist_coord_le_of_order_bound hOr S.u' S.offset12
  rw [← hY] at hUBound
  have hFieldBound := ZeroEstimates.Field.LowerBound.auxiliary_structure_of_components _ OnePoint.infty θ ε hThetaPos hThetaLtOne hε0 hg1 hg2 hg3 hUBound
  have hFTop : F = w.restrictValue p (S.expansionY.top w.W) := by
    rw [reduce_top, hF]; exact S.matrixIs.top.symm
  have hTopOpposite : Filtration2.IsOpposite (w.restrictValue p (S.expansionY.top w.W)) (w.restrictValue p (S.expansionY.neg2 w.W)) := by
    have h := reduce_smul_top_neg_opposite w.toLocalExpansionData p S.expansionY 1
    rwa [one_smul, one_smul] at h
  have hSmulOpposite : Filtration2.IsOpposite (t • F) (t • w.restrictValue p (S.expansionY.neg2 w.W)) := by
    rw [hFTop]; exact hTopOpposite.smul t
  have hk : Filtration2.CancelsOnSteps (t • F) (t • w.restrictValue p (S.expansionY.neg2 w.W)) y := by
    rw [hFTop, hY]; exact Filtration2.IsOpposite.compatible_smul_pair hTopOpposite S.topNegRel t
  have hζ := S.E.normSq_coord_le_of_swap S.u' S.offset12
  rw [← hY] at hζ
  have hDScale := S.D.tail_moment_le_pairing_infty_sub_degree t (by rw [← NNReal.coe_le_coe, NNReal.coe_one, htc]; exact hThetaLeOne)
    (by rw [htc]; exact hθ) (htT.trans hBetaPowLe)
  rw [← hF] at hDScale
  obtain ⟨V₀, hLoc20, hpr, hVProp8⟩ := S.zeroWitness S.D.c₀
  have hDApplied := S.D.dist_generic_fiber_reduce_le_approx_error (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (Slots.log_house_le_T_sq S S.D.c₀) S.D.c₀ rfl V₀ hLoc20 hpr _ hVProp8
  have hβ' : -((t : ℝ) * (S.D.hDigitSumMem + S.tolerance2)) ≤ pairing2 (S.Φ S.D.c₀) (t • w.restrictValue p (S.expansionY.neg2 w.W)) := by
    rw [inner_smul_right2]
    have h := mul_le_mul_of_nonneg_left S.negY hTNonneg
    unfold PairedCapData.Φ
    linarith
  rw [sub_sub] at hFieldBound
  have hSwap := ZeroEstimates.Field.LowerBound.swap _ OnePoint.infty (S.D.point2 S.D.c₀) ε hSmulOpposite hk hFieldBound hζ S.D.hasFiniteDegree hDScale hDApplied hβ'
  have hω : norm2 S.D.projectiveFiltration ^ 2 ≤ S.cardBound ^ 6 + 1 := by
    have h1 := Slots.normSq_coord_le_base_add S
    have h2 : S.cardBound ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h3 : S.hPhiControl ≤ S.cardBound ^ 6 := S.norm_sq_pulled_le
    linarith
  have hBetaDivLe : g.β / (2 * S.cardBound) ≤ ε := by rw [hEpsilonCoe]; exact beta_div_two_mul_le_exp_gap hTPos4 hη hEtaLe hβ.le
  have hEpsLeBeta : (ε : ℝ) ≤ g.β := by rw [hEpsilonCoe]; nlinarith
  have hnum := CombinedErrorBounds.combined_error_le_eps_mul_neg_pow (T := sc.T) (betaScale2 := S.E.transfer16.betaScale2) (k := S.E.cur.k) (lo := S.E.lo) (tolerance2 := S.tolerance2)
    (ny := norm2 y) (fNorm := norm2 F) (coordNorm2 := norm2 S.D.projectiveFiltration) (Or := Or) hT S.T_eq hβ hActivityGe hKNonneg
    (by rw [hOr2]; rfl) hBetaDivLe hEpsLeBeta hTNonneg htT hLoNonneg hELoLe hSProp S.hErrorBound14 hny (by rw [hY]; exact S.norm_sq_updated_le)
    (normOf_nonneg _) (by rw [hF]; exact S.norm_sq_partition_Y_le) (normOf_nonneg _) hω
  rw [normOf_smul] at hSwap
  rw [← hLocalErr] at hnum
  rw [hThirdOppD, hThirdOppE] at hSwap
  have hEpsDistLe : (ε : ℝ) * pairing2 S.E.projectiveFiltration S.D.projectiveFiltration ≤ ε * pairing2 (w.restrictValue p (S.xs S.D.c₀)) y + t * (S.D.hDigitSumMem + S.tolerance2) -
      (t * S.D.hDigitSumMem - 20 * g.β * sc.T ^ (-20 : ℤ)) + 4 * sc.T ^ (-9 : ℤ) * (t * norm2 F + ε * norm2 y) +
      norm2 S.D.projectiveFiltration * √((ε : ℝ) ^ 2 * ((norm2 y + 1) * sc.T ^ (-8 : ℤ)) +
        2 * ε * (localErr + t * norm2 F * (4 * sc.T ^ (-9 : ℤ) + √(2 * Or / S.E.cur.k) / S.E.transfer16.betaScale2))) := hSwap
  have hfin : (ε : ℝ) * pairing2 S.E.projectiveFiltration S.D.projectiveFiltration ≤ ε * (pairing2 (S.Φ S.D.c₀) y + S.cardBound ^ (-31 : ℤ)) := by
    clear * - hEpsDistLe hnum
    unfold PairedCapData.Φ
    linarith
  rw [← hY]
  exact le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)

end PairedCapData

end ZeroEstimates.Field.Quantitative2.LowerBound
