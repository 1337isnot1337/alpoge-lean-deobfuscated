/- Reading edition
Derives a uniform upper bound for the Gram pairing of iterated coordinates when the first
scaled cap interval precedes the second.
-/

module

public import P.Zeta.P.PairedFrobeniusCoordinates
public import P.Zeta.L.LargeScaleCapPairingBounds
public import P.Zeta.C.CapApproximationAtShiftedPoints
public import P.Zeta.C.CapCoordinateDegreeAndNormBounds
public import P.Zeta.C.CapOrderAndPairingsAtInfinity
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.P.ProjectivePairingSwapEstimate
public import P.ZeroEstimates.L.LocalPairingIncrementBound
public import P.ZeroEstimates.P.PrimeFrobeniusFiltrationIteration
public import P.ZeroEstimates.P.PowerDecayAndLogarithmEstimates
public import P.Zeta.S.ScaledEighthRootErrorBound
public import P.Filtrations.C.CellSplitCriteriaForOppositePairs

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FirstCapBeforeSecond

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p}

theorem le_of_sq_bound {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : x ^ 2 ≤ a) : x ≤ a := by
  nlinarith

theorem le_twice_bound_of_sq_error {n x coords4 T : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hOneLeBound5 : 1 ≤ coords4) (hT : 100 ≤ T) (hSqLe18 : x ^ 2 ≤ coords4)
    (h : n ^ 2 ≤ x ^ 2 + (x + 1) * T ^ (-8 : ℤ)) : n ≤ 2 * coords4 := by
  have hZpowBound : T ^ (-8 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have hZpowNonneg : 0 ≤ T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hx' := le_of_sq_bound hx hOneLeBound5 hSqLe18
  have h2 : n ^ 2 ≤ (2 * coords4) ^ 2 := by nlinarith
  nlinarith

end FirstCapBeforeSecond

open FirstCapBeforeSecond in
theorem gram_upper_of_first_cap_before_second : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] (N : ℕ) [NeZero N]
    (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : PermutingSymmetry w.toExt)
    (p : Place2 L) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) →
    pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord ≤ pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') + K * Q.coords4 ^ K * (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w sc g c σ₀ hOneLeI2 hAlphaLe bound12 indexType2 hOneLeC2 hScaledC2Le hCubicLeBlock hBlockDvd N hScaledBlockLe AlgNumbers hScaledLeD1 C hOneLeGamma2 hGammaLe cp p S Q ha
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hθ₀ := Q.hThetaZeroNonneg
  have hOneLeBound5 := Q.hOneLeScale6
  have hNonnegSum : 0 ≤ Q.eps3 + sc.T⁻¹ := by have := inv_nonneg.2 (show (0 : ℝ) ≤ sc.T by linarith); linarith
  suffices hGramUpper : pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord ≤
      pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') + 100 * Q.coords4 ^ 6 * (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) by
    have hSixthLeHundredth : Q.coords4 ^ 6 ≤ Q.coords4 ^ (100 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeBound5 (by norm_num)
    have hXe : 0 ≤ (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hNonnegSum _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSixthLeHundredth (by norm_num : (0 : ℝ) ≤ 100)) hXe
    linarith
  obtain ⟨V₀, hVAux, hpr, hStepError⟩ := Q.zeroWitness Q.D.c₀
  have hlh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PowerDecayEstimates.log_one_add_le_sq_of_le_pow2 hT (NumberField.house_nonneg _) (Q.D.houseBound3 _)
  have hCoordXEstimate := SphereCapData.norm_sq_le_of_good_combined_point (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh V₀ hVAux hpr _ hStepError
  have hCoordYEstimate := SphereCapData.norm_sq_le_of_good_swapped_point (D := Q.E) Q.u' Q.offset12
  have hnx := Q.norm_le_of_boundedBy.1
  have hny := Q.norm_le_of_boundedBy.2.2
  have hCoordXNormLe : norm2 Q.D.projectiveFiltration ≤ 2 * Q.coords4 := le_twice_bound_of_sq_error (normOf_nonneg _) (normOf_nonneg _) hOneLeBound5 hT hnx hCoordXEstimate
  have hCoordYNormLe : norm2 Q.E.projectiveFiltration ≤ 2 * Q.coords4 := le_twice_bound_of_sq_error (normOf_nonneg _) (normOf_nonneg _) hOneLeBound5 hT hny hCoordYEstimate
  have hXNormEq : norm2 Q.frobeniusIteratedFiltration = norm2 Q.D.projectiveFiltration := (Q.iterated_coords_norm_and_gram_eq (S.reduce2 Q.u')).1
  have hYNormEq : norm2 Q.secondIteratedCoord = norm2 Q.E.projectiveFiltration := (Q.iterated_coords_norm_and_gram_eq (S.reduce2 Q.u')).2.1
  have hXNormBound := le_of_sq_bound (normOf_nonneg _) hOneLeBound5 hnx
  have hYNormBound := le_of_sq_bound (normOf_nonneg _) hOneLeBound5 hny
  rcases le_or_gt 1 (Q.eps3 + sc.T⁻¹) with hX1 | hX1
  ·
    have h1 := (abs_le.mp (abs_inner_le_norm_mul_norm Q.frobeniusIteratedFiltration Q.secondIteratedCoord)).2
    have h2 := (abs_le.mp (abs_inner_le_norm_mul_norm (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u'))).1
    rw [hXNormEq, hYNormEq] at h1
    have hXe : 1 ≤ (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hX1 (by norm_num)
    have hZ2 : Q.coords4 * Q.coords4 ≤ Q.coords4 ^ 6 := by
      rw [← _root_.sq]
      exact pow_le_pow_right₀ hOneLeBound5 (by norm_num)
    have hp1 : norm2 Q.D.projectiveFiltration * norm2 Q.E.projectiveFiltration ≤ 2 * Q.coords4 * (2 * Q.coords4) :=
      mul_le_mul hCoordXNormLe hCoordYNormLe (normOf_nonneg _) (by linarith)
    have hp2 : norm2 (S.reduce2 (Q.xs Q.D.c₀)) * norm2 (S.reduce2 Q.u') ≤ Q.coords4 * Q.coords4 :=
      mul_le_mul hXNormBound hYNormBound (normOf_nonneg _) (by linarith)
    have hSixthPowNonneg : 0 ≤ Q.coords4 ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hXe hSixthPowNonneg
    nlinarith
  ·
    have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans Q.D.width_params_exist.1.2.2.2.1
    have hBetaPos : 0 < g.β := g.betaPos
    have hEtaPos := g.etaPos
    have hBetaLeActivity : g.β ≤ Q.E.transfer16.betaScale2 := Q.E.transfer16.betaLower
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hOneLePowB : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
    have hOneLePow : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
    have hPowBNonneg : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := by linarith
    have hPowBPrimeNonneg : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by linarith
    have hExpNegEtaPos : 0 < Real.exp (-g.η) := Real.exp_pos _
    have hExpNegEtaLtOne : Real.exp (-g.η) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hLoNonneg : 0 ≤ Q.E.lo := by linarith [Q.E.lamLower]
    have hHiNonneg : 0 ≤ Q.E.hi := hLoNonneg.trans Q.E.lo_le
    have hPowBPrimeMulLoLe : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo ≤ g.β * Q.coords4 :=
      (mul_le_mul_of_nonneg_left Q.E.lo_le hPowBPrimeNonneg).trans Q.hHiScale.2
    have hZT : Q.coords4 ≤ sc.T ^ 2 := by
      refine Q.hScaleLeT.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    obtain ⟨θ, hThetaCoe⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, hExpNegEtaPos.le⟩, rfl⟩
    obtain ⟨betaScale, hBetaScaleCoe⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hBetaPos.le⟩, rfl⟩
    obtain ⟨loScale, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = Q.E.lo := ⟨⟨_, hLoNonneg⟩, rfl⟩
    have hThetaLtOne : θ < 1 := by rw [← NNReal.coe_lt_coe, hThetaCoe, NNReal.coe_one]; exact hExpNegEtaLtOne
    have hThetaPos : 0 < θ := by rw [← NNReal.coe_pos, hThetaCoe]; exact hExpNegEtaPos
    have hOneSubThetaPos : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt hThetaLtOne
    obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * loScale) := ⟨_, rfl⟩
    have htc : (t : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) := by
      rw [htd, NNReal.coe_mul, NNReal.coe_mul, hThetaCoe, hloc]
      norm_cast
    obtain ⟨ε, hEpsilonEq⟩ : ∃ e : ℝ≥0, e = (1 - θ) * betaScale := ⟨_, rfl⟩
    have hEpsilonCoe : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
      rw [hEpsilonEq, NNReal.coe_mul, NNReal.coe_sub hThetaLtOne.le, NNReal.coe_one, hThetaCoe, hBetaScaleCoe]
    have hε0 : 0 < ε := by
      rw [hEpsilonEq]; exact mul_pos hOneSubThetaPos (by rw [← NNReal.coe_pos, hBetaScaleCoe]; exact hBetaPos)
    have hEpsilonDivEqBeta : ε / (1 - θ) = betaScale := by rw [hEpsilonEq, mul_div_cancel_left₀ _ hOneSubThetaPos.ne']
    have hTLeBetaMul : (t : ℝ) ≤ g.β * Q.coords4 := by
      rw [htc]
      exact (mul_le_of_le_one_left (mul_nonneg hPowBPrimeNonneg hLoNonneg) hExpNegEtaLtOne.le).trans hPowBPrimeMulLoLe
    obtain ⟨V₁, hV₁, hProjectionY, hStepErrorY⟩ := Q.witness12 Q.v₁
    rw [← Q.hCoeffEq23] at hProjectionY
    have hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → S.res.filtrationDefect Q.E.cur.D.supportFiltration OnePoint.infty q ≤ Q.E.inftyOrderBound Q.eps3 :=
      fun q hq => SphereCapData.endomorphism_orders_infty_le (D := Q.E) Q.v₁ V₁ hV₁ hProjectionY (Q.us Q.v₁) hStepErrorY Q.eps3 hθ₀ Q.hGramS q hq
    have hCurKNonneg : (0 : ℝ) ≤ Q.E.cur.k := Nat.cast_nonneg _
    have hActivityPos : 0 < Q.E.transfer16.betaScale2 := by linarith
    have hThetaZeroTermNonneg : 0 ≤ Q.E.inftyOrderBound Q.eps3 := by
      unfold SphereCapData.inftyOrderBound
      have : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
      positivity
    have hZpowBound : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
    have hTNegTwentyNonneg : 0 ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
    obtain ⟨scaledError, hScaledErrorEq⟩ : ∃ o : ℝ, o = ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.eps3 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k * Q.E.transfer16.betaScale2)) + g.β * (norm2 (S.reduce2 Q.u') + 1) * sc.T ^ (-8 : ℤ) +
        g.β * Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k * Q.E.transfer16.betaScale2 ^ 2) := ⟨_, rfl⟩
    have hThetaRatioNonneg : 0 ≤ Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k * Q.E.transfer16.betaScale2) := by positivity
    have hBetaRatioNonneg : 0 ≤ g.β * Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k * Q.E.transfer16.betaScale2 ^ 2) := by positivity
    have hBetaErrorNonneg : 0 ≤ g.β * (norm2 (S.reduce2 Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      have := normOf_nonneg (S.reduce2 Q.u'); positivity
    have hScaledErrorNonneg3 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.eps3 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k * Q.E.transfer16.betaScale2)) := by positivity
    have hY : Q.E.stepFiber Q.E.Y = Q.D.stepFiber Q.D.Y := by simp only [SphereCapData.stepFiber, Q.dataEq]
    have hOffsetE : Q.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have hOffsetD : Q.D.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have hErrorE : Q.E.hThirdOpposite = 4 * sc.T ^ (-9 : ℤ) := rfl
    have hErrorD : Q.D.hThirdOpposite = 4 * sc.T ^ (-9 : ℤ) := rfl
    have hYIterateEq : Q.secondIteratedCoord = (ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData p.1.P) (M := S.R))^[Q.b'] Q.E.projectiveFiltration := rfl
    have hXIterateEq : Q.frobeniusIteratedFiltration = (ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData p.1.P) (M := S.R))^[Q.b] Q.D.projectiveFiltration := rfl
    have hg1 : (t : ℝ) * (Q.E.baseWeightMass + Q.eps3) / θ - scaledError ≤
        ProjectiveFiltration.localPairing OnePoint.infty (θ⁻¹ • (t • Q.D.stepFiber Q.D.Y)) Q.secondIteratedCoord := by
      have hs : θ⁻¹ • (t • Q.D.stepFiber Q.D.Y) = ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * loScale) • Q.D.stepFiber Q.D.Y := by
        rw [smul_smul, htd, inv_mul_cancel_left₀ hThetaPos.ne']
      have hPowBPrimeNeZero : ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) ≠ 0 := by
        have := p.1.P.2.pos
        positivity
      rw [hs, hYIterateEq, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.local_pairing_eq2, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.up_infty,
        mul_div_cancel_left₀ _ hPowBPrimeNeZero]
      have hLoEstimate := SphereCapData.base_mass_sub_errors_le_local_pairing_infty (D := Q.E) hOr loScale hloc.le
      rw [hY, hloc, hOffsetE] at hLoEstimate
      have e1 : (t : ℝ) * (Q.E.baseWeightMass + Q.eps3) / θ =
          ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo * (Q.E.baseWeightMass + Q.eps3) := by
        rw [div_eq_iff (by rw [hThetaCoe]; exact hExpNegEtaPos.ne'), htc, hThetaCoe]
        ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left hLoEstimate hPowBPrimeNonneg
      linarith [hScaledErrorEq, hBetaRatioNonneg, hBetaErrorNonneg]
    have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm2 (S.reduce2 Q.u') ^ 2 - scaledError ≤
        ProjectiveFiltration.localPairing OnePoint.infty ((ε / (1 - θ)) • S.reduce2 Q.u') Q.secondIteratedCoord := by
      rw [hEpsilonDivEqBeta, hBetaScaleCoe, hYIterateEq, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.local_pairing_eq2, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.up_infty]
      have hBetaDivPowCoe : ((betaScale / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' := by
        rw [NNReal.coe_div, hBetaScaleCoe]
        norm_cast
      have hBetaDivPowLeActivity : ((betaScale / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.transfer16.betaScale2 := by
        rw [hBetaDivPowCoe]
        exact (div_le_self hBetaPos.le hOneLePow).trans hBetaLeActivity
      have hTerminalEstimate := SphereCapData.norm_sq_sub_errors_le_local_pairing_infty (D := Q.E) hOr Q.u' Q.offset12 _ hBetaDivPowLeActivity
      rw [hBetaDivPowCoe] at hTerminalEstimate
      have hinv : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹ = 1 :=
        mul_inv_cancel₀ (by linarith)
      have e2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * norm2 (S.reduce2 Q.u') ^ 2 -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * (norm2 (S.reduce2 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k * Q.E.transfer16.betaScale2 ^ 2)) =
          g.β * norm2 (S.reduce2 Q.u') ^ 2 - g.β * (norm2 (S.reduce2 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
            g.β * Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k * Q.E.transfer16.betaScale2 ^ 2) := by
        calc _ = (((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹) * (g.β * norm2 (S.reduce2 Q.u') ^ 2 -
              g.β * (norm2 (S.reduce2 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
              g.β * Q.E.inftyOrderBound Q.eps3 / (Q.E.cur.k * Q.E.transfer16.betaScale2 ^ 2)) := by ring
          _ = _ := by rw [hinv, one_mul]
      have := mul_le_mul_of_nonneg_left hTerminalEstimate hPowBPrimeNonneg
      rw [e2] at this
      linarith
    have hg3 : pairing2 (t • Q.D.stepFiber Q.D.Y) (S.reduce2 Q.u') ≤ (t : ℝ) * (Q.E.baseWeightMass + Q.eps3) := by
      have hGramYUpper : pairing2 (Q.D.stepFiber Q.D.Y) (S.reduce2 Q.u') ≤ Q.E.baseWeightMass + Q.eps3 := by
        rw [inner_comm]
        exact ((S.reduce_preserves_cancel_gram_box Q.hQuantDY Q.hQuantYB Q.hOppDY Q.hCancelDYU).2.1).trans_le Q.hGramUDY
      rw [inner_smul_left2]
      exact mul_le_mul_of_nonneg_left hGramYUpper (NNReal.coe_nonneg t)
    have hDistInftyLe : dist (Q.secondIteratedCoord.eval2 OnePoint.infty) (S.reduce2 Q.u') ≤
        Q.E.hThirdOpposite + √(2 * Q.E.inftyOrderBound Q.eps3 / Q.E.cur.k) / Q.E.transfer16.betaScale2 := by
      rw [hYIterateEq, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.eval2, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.up_infty]
      exact SphereCapData.dist_generic_fiber_infty_le2 (D := Q.E) hOr Q.u' Q.offset12
    have hInftyEstimate := ZeroEstimates.Field.LowerBound.auxiliary_structure_of_components _ OnePoint.infty θ ε hThetaPos hThetaLtOne hε0 hg1 hg2 hg3 hDistInftyLe
    have hOpposite2 := S.isOpposite_reduce Q.hQuantDY Q.hQuantYB Q.hOppDY
    have hScaledOpposite : Filtration2.IsOpposite (t • Q.D.stepFiber Q.D.Y) (t • S.reduce2 Q.hSymm) := hOpposite2.smul t
    have hk : Filtration2.CancelsOnSteps (t • Q.D.stepFiber Q.D.Y) (t • S.reduce2 Q.hSymm) (S.reduce2 Q.u') :=
      Filtration2.IsOpposite.compatible_smul_pair hOpposite2 (S.reduce_preserves_cancel_gram_box Q.hQuantDY Q.hQuantYB Q.hOppDY Q.hCancelDYU).1 t
    have hζ : norm2 Q.secondIteratedCoord ^ 2 ≤ norm2 (S.reduce2 Q.u') ^ 2 + (norm2 (S.reduce2 Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      rw [hYNormEq]; exact hCoordYEstimate
    obtain ⟨t₂, ht₂⟩ : ∃ x : ℝ≥0, x = t / (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
    have hTTwoCoe : (t₂ : ℝ) = t / ((p.1.P : ℕ) : ℝ) ^ Q.b := by
      rw [ht₂, NNReal.coe_div]
      norm_cast
    have hHiLeTTwo : Q.D.hi ≤ t₂ := by
      rw [hTTwoCoe, le_div_iff₀ (by linarith), mul_comm, htc]
      exact ha
    have hOneLeTTwo : (1 : ℝ) ≤ t₂ := hOneLeBeta.trans (Q.D.lamLower.trans (Q.D.lo_le.trans hHiLeTTwo))
    have hT₂ : (t₂ : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [hTTwoCoe]
      exact (div_le_self (NNReal.coe_nonneg t) hOneLePowB).trans
        (hTLeBetaMul.trans (mul_le_mul_of_nonneg_left hZT hBetaPos.le))
    have hScaledDifferenceLe : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.hDigitSumMem - Q.D.o) ≤
        ProjectiveFiltration.localPairing OnePoint.infty (t • Q.D.stepFiber Q.D.Y) Q.frobeniusIteratedFiltration - Q.frobeniusIteratedFiltration.degree4 := by
      rw [Q.degree_frobenius_scaling.1, hXIterateEq, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.local_pairing_eq2, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.up_infty, ← ht₂]
      have hinf := SphereCapData.tail_moment_le_pairing_infty_sub_degree (D := Q.D) t₂ (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact hOneLeTTwo)
        hHiLeTTwo hT₂
      have := mul_le_mul_of_nonneg_left hinf hPowBNonneg
      linarith
    obtain ⟨s₀, hs₀, -⟩ := Q.exists_common_frobenius_preimage Q.D.c₀
    have hDistFiberXLe : dist (Q.frobeniusIteratedFiltration.eval2 (s₀ : OnePoint (algClosureZMod p.1.P))) (S.reduce2 (Q.xs Q.D.c₀)) ≤ Q.D.hThirdOpposite := by
      rw [hXIterateEq, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.eval2, hs₀]
      exact SphereCapData.dist_generic_fiber_reduce_le_approx_error (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh Q.D.c₀ rfl V₀ hVAux hpr _ hStepError
    have hβ' : -((t : ℝ) * (Q.D.hDigitSumMem + Q.eps3)) ≤ pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (t • S.reduce2 Q.hSymm) := by
      have hkx := S.reduce_preserves_cancel_gram_box Q.hQuantDY Q.hQuantYB Q.hOppDY Q.hCancelDY
      have hsum := (Filtration2.FiltrationGeometry.compatible_iff_inner_add_eq_zero hOpposite2 (S.reduce2 (Q.xs Q.D.c₀))).mp hkx.1
      have h2 : -(Q.D.hDigitSumMem + Q.eps3) ≤ pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.hSymm) := by
        have := hkx.2.1
        have := Q.hGramDY
        linarith
      rw [inner_smul_right2]
      have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)
      linarith [show (t : ℝ) * -(Q.D.hDigitSumMem + Q.eps3) = -((t : ℝ) * (Q.D.hDigitSumMem + Q.eps3)) by ring]
    rw [sub_sub] at hInftyEstimate
    have hEpsilonGramLe : (ε : ℝ) * pairing2 Q.secondIteratedCoord Q.frobeniusIteratedFiltration ≤ ε * pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') +
        (t : ℝ) * (Q.D.hDigitSumMem + Q.eps3) - ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.hDigitSumMem - Q.D.o) +
        4 * sc.T ^ (-9 : ℤ) * (norm2 (t • Q.D.stepFiber Q.D.Y) + ε * norm2 (S.reduce2 Q.u')) +
        norm2 Q.frobeniusIteratedFiltration * √((ε : ℝ) ^ 2 * ((norm2 (S.reduce2 Q.u') + 1) * sc.T ^ (-8 : ℤ)) +
          2 * ε * (scaledError + norm2 (t • Q.D.stepFiber Q.D.Y) *
            (4 * sc.T ^ (-9 : ℤ) + √(2 * Q.E.inftyOrderBound Q.eps3 / Q.E.cur.k) / Q.E.transfer16.betaScale2))) :=
      ZeroEstimates.Field.LowerBound.swap _ OnePoint.infty (s₀ : OnePoint (algClosureZMod p.1.P)) ε hScaledOpposite hk hInftyEstimate hζ
        Q.iterated_coords_have_finite_degree.1 hScaledDifferenceLe hDistFiberXLe hβ'
    rw [normOf_smul] at hEpsilonGramLe
    have hNormFromZeroEq : norm2 Q.frobeniusIteratedFiltration = norm2 Q.D.projectiveFiltration := hXNormEq
    have hXNormLe : norm2 Q.frobeniusIteratedFiltration ≤ 2 * Q.coords4 := by rw [hNormFromZeroEq]; exact hCoordXNormLe
    have hNormYSqLe : norm2 (Q.D.stepFiber Q.D.Y) ^ 2 ≤ Q.coords4 := Q.norm_from_zero_filtration_eq.2
    have hnum := EighthRootErrorBounds.combined_error_le_eighth_root (Or := Q.E.inftyOrderBound Q.eps3) (k := (Q.E.cur.k : ℝ)) (t := (t : ℝ))
      hBetaPos hBetaLeActivity hOneLeBound5 hT hθ₀ hX1 hEtaPos g.etaLe Q.hEtaInvLe (NNReal.coe_nonneg t) hTLeBetaMul hPowBNonneg Q.pow_le.1 hPowBPrimeNonneg
      Q.pow_le.2 hLoNonneg (by linarith [hPowBPrimeMulLoLe]) hHiNonneg Q.upper_scale_le.2 hCurKNonneg rfl (normOf_nonneg _) hny (normOf_nonneg _) hNormYSqLe
      (normOf_nonneg _) hXNormLe hEpsilonCoe hScaledErrorEq
    have hScaledDifferenceEq : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.hDigitSumMem - Q.D.o) =
        (t : ℝ) * Q.D.hDigitSumMem - ((p.1.P : ℕ) : ℝ) ^ Q.b * (20 * g.β * sc.T ^ (-20 : ℤ)) := by
      rw [hTTwoCoe, hOffsetD, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (by linarith)]
    have hfin : (ε : ℝ) * pairing2 Q.secondIteratedCoord Q.frobeniusIteratedFiltration ≤
        ε * (pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') + 100 * Q.coords4 ^ 6 * (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8)) := by
      rw [hScaledDifferenceEq] at hEpsilonGramLe
      linarith
    have h2 := le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)
    rw [inner_comm]
    exact h2

end ZetaTheory.SmallDigitFold
