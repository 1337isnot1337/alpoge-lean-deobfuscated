/- Reading edition
Defines an iterated Frobenius lift of the coordinate filtration and combines size bounds
on T and β with pairing estimates to bound its Gram value against the reduced point up to
T^−31.
-/

module
public import P.AuxiliaryBounds.P.PairedSphereCapFiltrationConstraints
public import P.ZeroEstimates.S.SphereCapNumericalErrorBounds
public import P.ZeroEstimates.L.LocalPairingIncrementBound
public import P.ZeroEstimates.P.ProjectivePairingSwapEstimate
public import P.ZeroEstimates.I.IteratedFrobeniusFiltrationIdentities
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.R.ResidueFieldCardinalityLogSplit
public import P.ZeroEstimates.P.PrimeFrobeniusFiltrationIteration
public import P.ZeroEstimates.C.CombinedGramComparisonErrorBounds
public import P.ZeroEstimates.W.WeightedPowerScaleErrorBounds
public import P.AuxiliaryBounds.P.PrimePowerNormWeights

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairedCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (S : PairedCapData w sc g c σ₀ Nodes Grid N AlgNumbers C p)

def iteratedCoord : ProjectiveFiltration (primeFrobeniusData p.1.P) (w.A.res p.1.P).M :=
  (ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData p.1.P) (M := (w.A.res p.1.P).M))^[residueDegree3 p - 1] S.D.currentChainFiltration

namespace FrobeniusIterate

include S in
theorem hundred_le_T : 100 ≤ sc.T := by
  rw [S.T_eq]
  exact S.cardBound_ge_hundred.trans (le_self_pow₀ (by linarith [S.cardBound_ge_hundred]) (by norm_num))

include S in
theorem one_le_beta : 1 ≤ g.β := by
  obtain ⟨-, hW⟩ := S.D.hGood14
  obtain ⟨⟨-, -, h3, -⟩, -⟩ := hW
  exact (one_le_pow₀ (by linarith [hundred_le_T S])).trans h3

include S in
theorem stage_factor_le_T : residuePrimePower p ≤ sc.T := by
  obtain ⟨h1, h2⟩ := ResidueNorm.residue_card_log_split p
  rw [S.D.card_eq] at h2
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.D.c₀⟩
  have hP : 0 ≤ Real.log (underlyingPrime p : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)
  have : Real.log (residuePrimePower p) ≤ Real.log (Fintype.card C) := by linarith
  exact ((Real.log_le_log_iff (by linarith) hC).mp this).trans S.D.card_le

theorem local_pairing_frobenius_scaling (s : OnePoint (algClosureZMod p.1.P)) (z : (w.A.res p.1.P).M.F) (r : ℝ≥0) :
    ProjectiveFiltration.localPairing s (r • z) S.iteratedCoord =
      residuePrimePower p * ProjectiveFiltration.localPairing ((primeFrobeniusData p.1.P).up (residueDegree3 p - 1) s) ((r / placeBelow p) • z) S.D.currentChainFiltration :=
  PrimeFrobeniusIteration.local_pairing_eq2 _ _ _ _ _

theorem up_pointToModel_eq (hτ : S.D.frame4.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.frame4.τ • a) ^ ((p.1.P : ℕ) ^ (residueDegree3 p - 1)) = p.1.ι a) (v : C) :
    (primeFrobeniusData p.1.P).up (residueDegree3 p - 1) (S.E.point2 v) = S.D.point2 v := by
  unfold CapData.point2
  rw [PrimeFrobeniusIteration.up_pointToModel_eq, hQ, hτ, one_smul, S.hCoeffEq23]

theorem point_to_model_base_eq_zero : S.D.point2 S.D.c₀ = ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by
  unfold CapData.point2
  rw [S.D.ul_base_zero, _root_.smul_zero, map_zero]

end FrobeniusIterate

theorem iterated_coord_profile_bound (hτ : S.D.frame4.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.frame4.τ • a) ^ ((p.1.P : ℕ) ^ (residueDegree3 p - 1)) = p.1.ι a) (loNN : ℝ≥0)
    (hLoCoe3 : (loNN : ℝ) ≤ S.D.lo) (hLoUpper2 : (loNN : ℝ) ≤ g.β * S.cardBound ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.SatisfiesCapBounds S.iteratedCoord loNN (residuePrimePower p * S.D.hi).toNNReal S.D.baseAndLeftWeightMass S.D.hDigitSumMem := by
  have hT := FrobeniusIterate.hundred_le_T S
  have hβ := FrobeniusIterate.one_le_beta S
  have hPrimeParameterBound := FrobeniusIterate.one_le_primeNormPower p
  have hScaleAux := FrobeniusIterate.stage_factor_le_T S
  have hQPos9 : 0 < residuePrimePower p := by linarith
  have hQNeZero5 : residuePrimePower p ≠ 0 := hQPos9.ne'
  have hBaseLarge := S.cardBound_ge_hundred
  have hTEq5 := S.T_eq
  have hQMulOLe : residuePrimePower p * S.D.o ≤ S.capRadius := WeightedErrorBounds.weighted_neg_twenty_le_beta_neg_pow hBaseLarge hTEq5 g.beta_pos hQPos9.le hScaleAux
  have hx0 := normOf_nonneg (w.restrictValue p (S.xs S.D.c₀))
  have hxs : norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 ≤ S.cardBound ^ 6 := S.norm_sq_pulled_le
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    WeightedErrorBounds.log_one_add_le_sq_of_le_pow hT (NumberField.house_nonneg _) (S.D.houseBound3 v)
  have hHiPos : 0 < S.D.hi := lt_of_lt_of_le g.beta_pos (S.D.halfLeLo.trans S.D.lo_le)
  have hQHiNonneg : 0 ≤ residuePrimePower p * S.D.hi := mul_nonneg hQPos9.le hHiPos.le
  have hQHiCoeToNNReal : (((residuePrimePower p * S.D.hi).toNNReal : ℝ≥0) : ℝ) = residuePrimePower p * S.D.hi := Real.coe_toNNReal _ hQHiNonneg
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.beta_pos.le) (zpow_nonneg (by linarith) _)
  refine ⟨PrimeFrobeniusIteration.hasFiniteDegree _ S.D.hasFiniteDegree, ?_, ?_, ?_, ?_, ?_⟩
  · have hNormEq13 : norm2 S.iteratedCoord = norm2 S.D.currentChainFiltration := PrimeFrobeniusIteration.norm_eq2 _ _
    obtain ⟨V₀, hLoc20, hpr, hx⟩ := S.hRel13 S.D.c₀
    have h1 := S.D.normSq_coord_le_of_good (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (hh _) V₀ hLoc20 hpr _ hx
    have h2 := WeightedErrorBounds.add_one_mul_T_neg_eight_le_neg_pow hBaseLarge hTEq5 hx0 hxs
    rw [hNormEq13]
    show norm2 S.D.currentChainFiltration ^ 2 ≤ norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 + S.cardBound ^ (-200 : ℤ)
    linarith
  · have hDegreeEqQMul : S.iteratedCoord.degree4 = residuePrimePower p * S.D.currentChainFiltration.degree4 := PrimeFrobeniusIteration.eq_of_definition _ S.D.hasFiniteDegree
    have hUniformizationYEq : S.E.residuePartitionElement S.E.Y = S.D.residuePartitionElement S.D.Y := congrArg (partitionValue (w.A.res p.1.P)) S.hYEq10
    rw [hUniformizationYEq, FrobeniusIterate.local_pairing_frobenius_scaling, hDegreeEqQMul, PrimeFrobeniusIteration.up_infty, hQHiCoeToNNReal]
    set r : ℝ≥0 := (residuePrimePower p * S.D.hi).toNNReal / FrobeniusIterate.placeBelow p with hr'
    have hr : (r : ℝ) = S.D.hi := by
      rw [hr', NNReal.coe_div, FrobeniusIterate.coe_primePowerWeight, hQHiCoeToNNReal]
      field_simp
    have h := S.D.localPairing_infty_lower r (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hr]; exact hhi) (by rw [hr])
      (by rw [hr]; exact S.D.upperScaleNN_le_two_mul2)
    rw [hr] at h
    have h' := mul_le_mul_of_nonneg_left h hQPos9.le
    linarith
  · intro v
    have hShiftedXEq : S.E.shiftedX v = S.D.shiftedX v := by simp only [CapData.shiftedX, S.X_eq, S.hCoeffEq23, S.hYEq10]
    have hF : S.E.residuePartitionElement (fun o => (S.E.shiftedX v o, S.E.frame4.T₀ o)) = S.D.residuePartitionElement (fun o => (S.D.shiftedX v o, S.D.frame4.T₀ o)) := by
      rw [hShiftedXEq, S.hTZeroEq]
    rw [hF, FrobeniusIterate.local_pairing_frobenius_scaling, FrobeniusIterate.up_pointToModel_eq S hτ hQ]
    set r : ℝ≥0 := loNN / FrobeniusIterate.placeBelow p with hr'
    have hr : (r : ℝ) = loNN / residuePrimePower p := by rw [hr', NNReal.coe_div, FrobeniusIterate.coe_primePowerWeight]
    have h := S.D.localPairing_root_lower v r (by rw [hr]; exact (div_le_self (NNReal.coe_nonneg loNN) hPrimeParameterBound).trans hLoCoe3)
    have h' := mul_le_mul_of_nonneg_left h hQPos9.le
    have e : residuePrimePower p * ((r : ℝ) * S.D.baseAndLeftWeightMass) = loNN * S.D.baseAndLeftWeightMass := by rw [hr]; field_simp
    linarith
  · intro v
    obtain ⟨V, hV, hp, hxv⟩ := S.hRel13 v
    rw [FrobeniusIterate.local_pairing_frobenius_scaling, FrobeniusIterate.up_pointToModel_eq S hτ hQ]
    have hδ : (S.δ : ℝ) = S.cardBound ^ (-40 : ℤ) := Real.coe_toNNReal _ (zpow_nonneg (by linarith) _)
    set r : ℝ≥0 := S.δ * loNN / FrobeniusIterate.placeBelow p with hr'
    have hr : (r : ℝ) = S.cardBound ^ (-40 : ℤ) * loNN / residuePrimePower p := by
      rw [hr', NNReal.coe_div, FrobeniusIterate.coe_primePowerWeight, NNReal.coe_mul, hδ]
    have hScaledNegFortyLeBeta : S.cardBound ^ (-40 : ℤ) * loNN ≤ g.β := by
      have e : S.cardBound ^ (-40 : ℤ) * S.cardBound ^ 2 = S.cardBound ^ (-38 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt (by linarith))]
        norm_num
      have hNegThirtyEightLeOne : S.cardBound ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
      calc S.cardBound ^ (-40 : ℤ) * loNN ≤ S.cardBound ^ (-40 : ℤ) * (g.β * S.cardBound ^ 2) :=
            mul_le_mul_of_nonneg_left hLoUpper2 (zpow_nonneg (by linarith) _)
        _ = g.β * (S.cardBound ^ (-40 : ℤ) * S.cardBound ^ 2) := by ring
        _ ≤ g.β * 1 := by rw [e]; exact mul_le_mul_of_nonneg_left hNegThirtyEightLeOne g.beta_pos.le
        _ = g.β := mul_one _
    have hRadiusLe8 : (r : ℝ) ≤ S.D.frame4.betaScale2 := by
      rw [hr, S.hBetaEq7]
      exact (div_le_self (mul_nonneg (zpow_nonneg (by linarith) _) (NNReal.coe_nonneg loNN)) hPrimeParameterBound).trans hScaledNegFortyLeBeta
    have h := S.D.localPairing_lower_of_good (S.D.ul v) (S.D.off v) (hh v) v rfl V hV hp (S.xs v) hxv r hRadiusLe8
    rw [S.reduced_first_norm_eq_base v] at h
    have hScaleEstimate := WeightedErrorBounds.weighted_product_le_beta_neg_pow hBaseLarge hTEq5 g.beta_pos (NNReal.coe_nonneg loNN) hLoUpper2 hx0 hxs
    have h' := mul_le_mul_of_nonneg_left h hQPos9.le
    have key : residuePrimePower p * ((r : ℝ) * norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 -
        r * (norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        S.cardBound ^ (-40 : ℤ) * loNN * norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 -
        S.cardBound ^ (-40 : ℤ) * loNN * ((norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) := by
      rw [hr]
      field_simp
    show ((S.δ * loNN : ℝ≥0) : ℝ) * norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 - g.β * S.cardBound ^ (-140 : ℤ) ≤
      residuePrimePower p * ProjectiveFiltration.localPairing (S.D.point2 v) (r • w.restrictValue p (S.xs v)) S.D.currentChainFiltration
    rw [NNReal.coe_mul, hδ]
    linarith
  · have hGramEq : pairing2 S.iteratedCoord (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) (w.restrictValue p (S.B.neg2 w.W))) =
        pairing2 S.D.currentChainFiltration (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) (w.restrictValue p (S.B.neg2 w.W))) := PrimeFrobeniusIteration.gram_iterate_frobenius_constant_lift _ _ _
    rw [hGramEq, hQHiCoeToNNReal]
    have h := S.D.gram_coord_lower_bound S.B S.hB
    have h' := mul_le_mul_of_nonneg_left h hQHiNonneg
    have hBetaTSqPos : 0 < g.β * sc.T ^ 2 := mul_pos g.beta_pos (pow_pos (by linarith) 2)
    have hHiDivBetaTSqLeOne : S.D.hi / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ S.D.upperScaleNN_le_two_mul2 hBetaTSqPos.le
    have key : residuePrimePower p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) ≤ residuePrimePower p * S.D.o := by
      calc residuePrimePower p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) = residuePrimePower p * S.D.o * (S.D.hi / (g.β * sc.T ^ 2)) := by ring
        _ ≤ residuePrimePower p * S.D.o * 1 := mul_le_mul_of_nonneg_left hHiDivBetaTSqLeOne (mul_nonneg hQPos9.le ho)
        _ = residuePrimePower p * S.D.o := mul_one _
    linarith

theorem gram_iterated_coord_le (hτ : S.D.frame4.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.frame4.τ • a) ^ ((p.1.P : ℕ) ^ (residueDegree3 p - 1)) = p.1.ι a)
    (hη : S.cardBound⁻¹ ≤ g.η) (hEtaLe : g.η ≤ 1) (hθ : S.E.hi ≤ Real.exp (-g.η) * S.D.lo * residuePrimePower p)
    (hThetaLeOne : 1 ≤ Real.exp (-g.η) * S.D.lo * residuePrimePower p) (hThetaUpper3 : Real.exp (-g.η) * S.D.lo * residuePrimePower p ≤ g.β * S.cardBound ^ 3) :
    pairing2 S.iteratedCoord S.E.currentChainFiltration ≤ pairing2 (w.restrictValue p S.u') (S.Φ S.D.c₀) + S.cardBound ^ (-31 : ℤ) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT := FrobeniusIterate.hundred_le_T S
  have hβ := FrobeniusIterate.one_le_beta S
  have hPrimeParameterBound := FrobeniusIterate.one_le_primeNormPower p
  have hQPos9 : 0 < residuePrimePower p := by linarith
  have hQNeZero5 : residuePrimePower p ≠ 0 := hQPos9.ne'
  have hBaseLarge := S.cardBound_ge_hundred
  have hTEq5 := S.T_eq
  have hlo : g.β ≤ S.D.lo := S.D.halfLeLo
  have hEtaBound := g.eta_pos
  obtain ⟨thetaReal, hThetaRealEq⟩ : ∃ t : ℝ, t = Real.exp (-g.η) := ⟨_, rfl⟩
  rw [← hThetaRealEq] at hθ hThetaLeOne hThetaUpper3
  have hThetaRealPos : 0 < thetaReal := hThetaRealEq ▸ Real.exp_pos _
  have hThetaRealNeZero : thetaReal ≠ 0 := hThetaRealPos.ne'
  have hThetaRealLtOne : thetaReal < 1 := by
    have := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero, ← hThetaRealEq] at this
  have hThirdLeThetaReal : 1 / 3 ≤ thetaReal := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp (-1) ≤ thetaReal := hThetaRealEq ▸ Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) h3.le
    linarith
  have hLoQNonneg : 0 ≤ S.D.lo * residuePrimePower p := mul_nonneg (g.beta_pos.le.trans hlo) hQPos9.le
  have hLoQLeBetaCube : S.D.lo * residuePrimePower p ≤ 3 * g.β * S.cardBound ^ 3 := by
    have := mul_le_mul_of_nonneg_right hThirdLeThetaReal hLoQNonneg
    linarith
  have hQLeThreeCardCube : residuePrimePower p ≤ 3 * S.cardBound ^ 3 := by
    have : g.β * residuePrimePower p ≤ g.β * (3 * S.cardBound ^ 3) := by
      have := mul_le_mul_of_nonneg_right hlo hQPos9.le
      linarith
    exact le_of_mul_le_mul_left this g.beta_pos
  obtain ⟨θ, hThetaCoe2⟩ : ∃ t : ℝ≥0, (t : ℝ) = thetaReal := ⟨⟨thetaReal, hThetaRealPos.le⟩, rfl⟩
  obtain ⟨b, hbc⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨g.β, g.beta_pos.le⟩, rfl⟩
  obtain ⟨scaledLo, hScaledLoCoe⟩ : ∃ t : ℝ≥0, (t : ℝ) = thetaReal * S.D.lo * residuePrimePower p :=
    ⟨⟨thetaReal * S.D.lo * residuePrimePower p, by have := mul_nonneg hThetaRealPos.le hLoQNonneg; linarith⟩, rfl⟩
  rw [← hScaledLoCoe] at hθ hThetaLeOne hThetaUpper3
  have hThetaPos : 0 < θ := NNReal.coe_pos.mp (hThetaCoe2 ▸ hThetaRealPos)
  have hThetaLtOne : θ < 1 := NNReal.coe_lt_coe.mp (by rw [hThetaCoe2, NNReal.coe_one]; exact hThetaRealLtOne)
  obtain ⟨ε, hEpsEq⟩ : ∃ e : ℝ≥0, e = (1 - θ) * b := ⟨_, rfl⟩
  have hEpsCoe : (ε : ℝ) = (1 - thetaReal) * g.β := by
    rw [hEpsEq, NNReal.coe_mul, NNReal.coe_sub hThetaLtOne.le, NNReal.coe_one, hThetaCoe2, hbc]
  have hBetaDivLeEps : g.β / (2 * S.cardBound) ≤ (ε : ℝ) := by
    rw [hEpsCoe, hThetaRealEq]
    exact beta_div_two_mul_le_exp_gap (by linarith) hη hEtaLe g.beta_pos.le
  have hEpsPos : (0 : ℝ) < ε := lt_of_lt_of_le (div_pos g.beta_pos (by linarith)) hBetaDivLeEps
  have hε0 : 0 < ε := NNReal.coe_pos.mp hEpsPos
  have hEpsDivEqB : ε / (1 - θ) = b := by
    rw [hEpsEq]
    exact mul_div_cancel_left₀ b (tsub_pos_of_lt hThetaLtOne).ne'
  obtain ⟨V₀, hLoc20, hpr, hx⟩ := S.hRel13 S.D.c₀
  have hh := WeightedErrorBounds.log_one_add_le_sq_of_le_pow hT (NumberField.house_nonneg _) (S.D.houseBound3 S.D.c₀)
  have hDataAux := FrobeniusIterate.point_to_model_base_eq_zero S
  have hUpZero := PrimeFrobeniusIteration.up_zero (P := p.1.P) (residueDegree3 p - 1)
  have hbx : w.restrictValue p (S.expansion4.top w.W) = S.D.residuePartitionElement S.D.frame4.X := (reduce_top w.toLocalExpansionData p S.expansion4).trans S.hBX.top
  have hUniformizationXEq : S.E.residuePartitionElement S.E.frame4.X = S.D.residuePartitionElement S.D.frame4.X := congrArg (partitionValue (w.A.res p.1.P)) S.X_eq
  have hx0 := normOf_nonneg (w.restrictValue p (S.xs S.D.c₀))
  have hxs : norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 ≤ S.cardBound ^ 6 := S.norm_sq_pulled_le
  have hCardBoundNonneg : (0 : ℝ) ≤ S.cardBound := by linarith
  have hReducedNormLeCube : norm2 (w.restrictValue p (S.xs S.D.c₀)) ≤ S.cardBound ^ 3 :=
    FrobeniusIterate.le_of_sq_le_sq_of_nonneg3 hx0 (pow_nonneg hCardBoundNonneg 3) (hxs.trans_eq (by ring))
  have hF0 := normOf_nonneg (S.D.residuePartitionElement S.D.frame4.X)
  have hXNormLeCardBound : norm2 (S.D.residuePartitionElement S.D.frame4.X) ≤ S.cardBound :=
    FrobeniusIterate.le_of_sq_le_sq_of_nonneg3 hF0 hCardBoundNonneg (S.norm_sq_partition_X_le.trans (by nlinarith))
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.beta_pos.le) (zpow_nonneg (by linarith) _)
  have hTNegEightNonneg : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  obtain ⟨offset, hOffsetEq⟩ : ∃ o : ℝ, o = S.D.lo * residuePrimePower p * S.tolerance2 + residuePrimePower p * S.D.o +
      g.β * (norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ o : ℝ, o = (scaledLo : ℝ) * (S.D.baseMoment + S.tolerance2) := ⟨_, rfl⟩
  have hScaledNormTermNonneg : 0 ≤ g.β * (norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) :=
    mul_nonneg (mul_nonneg g.beta_pos.le (by linarith)) hTNegEightNonneg
  have hLoQMulNonneg : 0 ≤ S.D.lo * residuePrimePower p * S.tolerance2 := mul_nonneg hLoQNonneg S.hErrorNonneg20
  have hQONonneg := mul_nonneg hQPos9.le ho
  have h1 : m / θ - offset ≤ ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (θ⁻¹ • (scaledLo • S.D.residuePartitionElement S.D.frame4.X)) S.iteratedCoord := by
    rw [_root_.smul_smul, FrobeniusIterate.local_pairing_frobenius_scaling, hUpZero]
    have hr : ((θ⁻¹ * scaledLo / FrobeniusIterate.placeBelow p : ℝ≥0) : ℝ) = S.D.lo := by
      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, FrobeniusIterate.coe_primePowerWeight, hThetaCoe2, hScaledLoCoe, div_eq_iff hQNeZero5,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hThetaRealNeZero, one_mul]
    have hc := S.D.extension_zero _ hr.le
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc hQPos9.le
    have em : m / (θ : ℝ) = S.D.lo * residuePrimePower p * (S.D.baseMoment + S.tolerance2) := by
      rw [hm, hScaledLoCoe, hThetaCoe2, div_eq_iff hThetaRealNeZero]
      ring
    rw [em, hOffsetEq]
    linarith
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 - offset ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) ((ε / (1 - θ)) • w.restrictValue p (S.xs S.D.c₀)) S.iteratedCoord := by
    rw [hEpsDivEqB, FrobeniusIterate.local_pairing_frobenius_scaling, hUpZero, ← hDataAux, hbc]
    have hr : ((b / FrobeniusIterate.placeBelow p : ℝ≥0) : ℝ) = g.β / residuePrimePower p := by
      rw [NNReal.coe_div, FrobeniusIterate.coe_primePowerWeight, hbc]
    have hRadiusLe8 : ((b / FrobeniusIterate.placeBelow p : ℝ≥0) : ℝ) ≤ S.D.frame4.betaScale2 := by
      rw [hr, S.hBetaEq7]
      exact div_le_self g.beta_pos.le hPrimeParameterBound
    have hc := S.D.localPairing_lower_of_good (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ hLoc20 hpr (S.xs S.D.c₀) hx _ hRadiusLe8
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc hQPos9.le
    have key : residuePrimePower p * (g.β / residuePrimePower p * norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 - g.β / residuePrimePower p * (norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        g.β * norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 - g.β * (norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
      field_simp
    rw [hOffsetEq]
    linarith
  have h3 : pairing2 (scaledLo • S.D.residuePartitionElement S.D.frame4.X) (w.restrictValue p (S.xs S.D.c₀)) ≤ m := by
    rw [inner_smul_left2, inner_comm, hm]
    exact mul_le_mul_of_nonneg_left S.gram_pulled_le_baseMoment (NNReal.coe_nonneg scaledLo)
  have h4 : dist (S.iteratedCoord.eval2 ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P))) (w.restrictValue p (S.xs S.D.c₀)) ≤ S.D.hThirdOpposite := by
    have e : S.iteratedCoord.eval2 ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) = S.D.currentChainFiltration.eval2 ((primeFrobeniusData p.1.P).up (residueDegree3 p - 1) ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P))) := PrimeFrobeniusIteration.eval2 _ _ _
    rw [e, hUpZero, ← hDataAux]
    exact S.D.dist_reduction_le_approxError (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ hLoc20 hpr _ hx
  have G : (ε : ℝ) * norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 - offset - norm2 (scaledLo • S.D.residuePartitionElement S.D.frame4.X) * S.D.hThirdOpposite ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (scaledLo • S.D.residuePartitionElement S.D.frame4.X ⊞₂ ε • w.restrictValue p (S.xs S.D.c₀)) S.iteratedCoord - ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (scaledLo • S.D.residuePartitionElement S.D.frame4.X) S.iteratedCoord :=
    auxiliary_structure_of_components (p.1.P : ℕ) ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) θ ε hThetaPos hThetaLtOne hε0 h1 h2 h3 h4
  have hScaledOpposite : Filtration2.IsOpposite (scaledLo • S.D.residuePartitionElement S.D.frame4.X) (scaledLo • w.restrictValue p (S.expansion4.neg2 w.W)) := by
    rw [← hbx]
    exact FrobeniusIterate.smul_box_eq_zero S.hReducedOpposite scaledLo
  have hk : Filtration2.CancelsOnSteps (scaledLo • S.D.residuePartitionElement S.D.frame4.X) (scaledLo • w.restrictValue p (S.expansion4.neg2 w.W)) (w.restrictValue p (S.xs S.D.c₀)) := by
    rw [← hbx]
    exact FrobeniusIterate.compatible_smul S.hReducedCancels scaledLo
  have hEpsNormSqSubLe : (ε : ℝ) * norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 - (offset + norm2 (scaledLo • S.D.residuePartitionElement S.D.frame4.X) * S.D.hThirdOpposite) ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (scaledLo • S.D.residuePartitionElement S.D.frame4.X ⊞₂ ε • w.restrictValue p (S.xs S.D.c₀)) S.iteratedCoord - ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (scaledLo • S.D.residuePartitionElement S.D.frame4.X) S.iteratedCoord := by
    linarith [G]
  have hNormEq13 : norm2 S.iteratedCoord = norm2 S.D.currentChainFiltration := PrimeFrobeniusIteration.norm_eq2 _ _
  have hζ : norm2 S.iteratedCoord ^ 2 ≤ norm2 (w.restrictValue p (S.xs S.D.c₀)) ^ 2 + (norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
    rw [hNormEq13]
    exact S.D.normSq_coord_le_of_good (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh V₀ hLoc20 hpr _ hx
  have htT : (scaledLo : ℝ) ≤ g.β * sc.T ^ 2 := by
    refine hThetaUpper3.trans (mul_le_mul_of_nonneg_left ?_ g.beta_pos.le)
    rw [hTEq5, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLocalPairingLower : -S.E.o ≤ ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (scaledLo • S.D.residuePartitionElement S.D.frame4.X) S.E.currentChainFiltration - S.E.currentChainFiltration.degree4 := by
    have := S.E.localPairing_base_lower scaledLo (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact hThetaLeOne) hθ htT
    rwa [hUniformizationXEq] at this
  have hReducedUAux := S.E.dist_coord_le_of_order_bound S.exists_threshold_order_infty_le S.u' S.hEval23
  have hβ' : -((scaledLo : ℝ) * S.tolerance2) ≤ pairing2 (w.restrictValue p S.u') (scaledLo • w.restrictValue p (S.expansion4.neg2 w.W)) := by
    rw [inner_smul_right2]
    have := mul_le_mul_of_nonneg_left S.hGramLower5 (NNReal.coe_nonneg scaledLo)
    linarith
  have hEpsGramLe : (ε : ℝ) * pairing2 S.iteratedCoord S.E.currentChainFiltration ≤ (ε : ℝ) * pairing2 (w.restrictValue p S.u') (w.restrictValue p (S.xs S.D.c₀)) + (scaledLo : ℝ) * S.tolerance2 - -S.E.o +
      (S.E.hThirdOpposite + √(2 * S.E.thetaError (6 * S.E.hThirdOpposite * √sc.T) / S.E.cur.k) / S.E.frame4.betaScale2) *
        (norm2 (scaledLo • S.D.residuePartitionElement S.D.frame4.X) + (ε : ℝ) * norm2 (w.restrictValue p (S.xs S.D.c₀))) +
      norm2 S.E.currentChainFiltration * √((ε : ℝ) ^ 2 *
        ((norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) + 2 * (ε : ℝ) * (offset + norm2 (scaledLo • S.D.residuePartitionElement S.D.frame4.X) * S.D.hThirdOpposite)) :=
    swap (p.1.P : ℕ) ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) OnePoint.infty ε hScaledOpposite hk hEpsNormSqSubLe hζ S.E.hasFiniteDegree hLocalPairingLower hReducedUAux hβ'
  have hScaledXNormNonneg := normOf_nonneg (scaledLo • S.D.residuePartitionElement S.D.frame4.X)
  have hz : norm2 (scaledLo • S.D.residuePartitionElement S.D.frame4.X) ≤ g.β * S.cardBound ^ 4 := by
    rw [normOf_smul]
    calc (scaledLo : ℝ) * norm2 (S.D.residuePartitionElement S.D.frame4.X) ≤ (g.β * S.cardBound ^ 3) * S.cardBound :=
          mul_le_mul hThetaUpper3 hXNormLeCardBound hF0 (mul_nonneg g.beta_pos.le (pow_nonneg hCardBoundNonneg 3))
      _ = g.β * S.cardBound ^ 4 := by ring
  have hENormNonneg := normOf_nonneg S.E.currentChainFiltration
  have hENormLeTwiceCube : norm2 S.E.currentChainFiltration ≤ 2 * S.cardBound ^ 3 := by
    have h1 := S.E.normSq_coord_le_of_swap S.u' S.hEval23
    have h2 := WeightedErrorBounds.add_one_mul_T_neg_eight_le_neg_pow hBaseLarge hTEq5 (normOf_nonneg (w.restrictValue p S.u')) S.norm_sq_updated_le
    have h3 : S.cardBound ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ S.cardBound ^ 6 := one_le_pow₀ (by linarith)
    refine FrobeniusIterate.le_of_sq_le_sq_of_nonneg3 hENormNonneg (by have := pow_nonneg hCardBoundNonneg 3; linarith) ?_
    have e : (2 * S.cardBound ^ 3) ^ 2 = 4 * S.cardBound ^ 6 := by ring
    rw [e]
    linarith [S.norm_sq_updated_le]
  have hCurKPos : (0 : ℝ) < S.E.cur.k := by
    rw [S.E.cur.hk]
    exact_mod_cast Nat.ceil_pos.mpr (pow_pos (by linarith) 60)
  have ho₂ : S.E.hThirdOpposite + √(2 * S.E.thetaError (6 * S.E.hThirdOpposite * √sc.T) / S.E.cur.k) / S.E.frame4.betaScale2 ≤
      9 * sc.T ^ (-3 : ℤ) :=
    GramComparisonErrors.sqrt_error_le_nine_mul_inv_cube hT hβ S.E.frame4.base_le hCurKPos
  have hErrorSumNonneg : 0 ≤ S.E.hThirdOpposite + √(2 * S.E.thetaError (6 * S.E.hThirdOpposite * √sc.T) / S.E.cur.k) / S.E.frame4.betaScale2 :=
    add_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))
      (div_nonneg (Real.sqrt_nonneg _) (g.beta_pos.le.trans S.E.frame4.base_le))
  have hE := GramComparisonErrors.combined_error_le_eps_mul_inv_pow (cardBound2 := S.cardBound) (T := sc.T) (β := g.β) (ε := (ε : ℝ)) (t := (scaledLo : ℝ))
    (nz := norm2 (scaledLo • S.D.residuePartitionElement S.D.frame4.X)) (hPhiControl := norm2 (w.restrictValue p (S.xs S.D.c₀))) (coordNorm := norm2 S.E.currentChainFiltration)
    (o₂ := S.E.hThirdOpposite + √(2 * S.E.thetaError (6 * S.E.hThirdOpposite * √sc.T) / S.E.cur.k) / S.E.frame4.betaScale2) (tolerance2 := S.tolerance2)
    (loMulQ := S.D.lo * residuePrimePower p) (Q := residuePrimePower p) (offsetE := S.E.o) (o₁ := (norm2 (w.restrictValue p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))
    (g := offset + norm2 (scaledLo • S.D.residuePartitionElement S.D.frame4.X) * S.D.hThirdOpposite) hBaseLarge hTEq5 hβ hBetaDivLeEps (NNReal.coe_nonneg scaledLo) hThetaUpper3 hScaledXNormNonneg hz hx0 hReducedNormLeCube hENormNonneg hENormLeTwiceCube
    hErrorSumNonneg ho₂ S.hErrorNonneg20 S.hErrorBound14 hQPos9.le hQLeThreeCardCube hLoQNonneg hLoQLeBetaCube rfl (mul_nonneg (by linarith) hTNegEightNonneg) le_rfl
    (add_nonneg (by rw [hOffsetEq]; linarith) (mul_nonneg hScaledXNormNonneg (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))))
    (le_of_eq (by subst hOffsetEq; rfl))
  have hfin : (ε : ℝ) * pairing2 S.iteratedCoord S.E.currentChainFiltration ≤ (ε : ℝ) * (pairing2 (w.restrictValue p S.u') (w.restrictValue p (S.xs S.D.c₀)) + S.cardBound ^ (-31 : ℤ)) := by
    rw [mul_add]
    linarith [hEpsGramLe, hE]
  exact le_of_mul_le_mul_left hfin hEpsPos

end PairedCapData

end ZeroEstimates.Field.Quantitative2.LowerBound
