/- Reading edition
Collects integer‑power identities and inequalities for t ≥ 100, such as (x + 1)(t³⁰)^−8 ≤
t^−200, then uses them to compare a Gram value with an iterated lift up to T^−31.
-/

module
public import P.AuxiliaryBounds.P.PairedSphereCapFiltrationConstraints
public import P.ZeroEstimates.S.SphereCapNumericalErrorBounds
public import P.ZeroEstimates.F.FinitePointGramComparison
public import P.AuxiliaryBounds.S.SplitUniformizationIdentity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.PowerArith

theorem pow_thirty_zpow (t : ℝ) (k : ℤ) : (t ^ 30) ^ k = t ^ (30 * k) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

theorem zpow_mul_zpow_of_pos {t : ℝ} (ht : 0 < t) (a b : ℤ) : t ^ a * t ^ b = t ^ (a + b) :=
  (zpow_add₀ ht.ne' a b).symm

theorem zpow_le_zpow_of_one_le {t : ℝ} (ht : 1 ≤ t) {a b : ℤ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  zpow_le_zpow_right₀ ht h

theorem mul_neg_zpow_add_le_neg_zpow {t : ℝ} (ht : 100 ≤ t) : 20 * t ^ (-600 : ℤ) + t ^ (-142 : ℤ) ≤ t ^ (-140 : ℤ) := by
  have hScalarCondition : 0 < t := by linarith
  have h1 : t ^ (-600 : ℤ) ≤ t ^ (-142 : ℤ) := zpow_le_zpow_of_one_le (by linarith) (by norm_num)
  have h2 : t ^ (2 : ℤ) * t ^ (-142 : ℤ) = t ^ (-140 : ℤ) := by rw [zpow_mul_zpow_of_pos hScalarCondition]; norm_num
  have h3 : (21 : ℝ) ≤ t ^ (2 : ℤ) := by
    have : t ^ (2 : ℤ) = t ^ 2 := by exact_mod_cast zpow_natCast t 2
    rw [this]; nlinarith
  have h4 : 0 ≤ t ^ (-142 : ℤ) := by positivity
  nlinarith

theorem mul_pow_thirty_neg_eight_le {t x : ℝ} (ht : 100 ≤ t) (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ t ^ 6) :
    (x + 1) * (t ^ 30) ^ (-8 : ℤ) ≤ t ^ (-200 : ℤ) := by
  have hScalarCondition : 0 < t := by linarith
  rw [pow_thirty_zpow]
  have hExpEqPow2 : t ^ (3 : ℤ) = t ^ 3 := by exact_mod_cast zpow_natCast t 3
  have hx3 : x ≤ t ^ 3 := by
    have hp : 0 < x + t ^ 3 := by positivity
    nlinarith
  have h1 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have h3 : x + 1 ≤ 2 * t ^ (3 : ℤ) := by rw [hExpEqPow2]; linarith
  have h4 : (2 : ℝ) ≤ t ^ (37 : ℤ) := by
    have : t ^ (37 : ℤ) = t ^ 37 := by exact_mod_cast zpow_natCast t 37
    rw [this]; nlinarith [le_self_pow₀ (show (1 : ℝ) ≤ t by linarith) (show (37 : ℕ) ≠ 0 by norm_num)]
  have ha : 0 ≤ t ^ ((30 : ℤ) * (-8 : ℤ)) := by positivity
  calc (x + 1) * t ^ ((30 : ℤ) * (-8 : ℤ)) ≤ (2 * t ^ (3 : ℤ)) * t ^ ((30 : ℤ) * (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_right h3 ha
    _ = 2 * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) := by ring
    _ ≤ t ^ (37 : ℤ) * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = t ^ (-200 : ℤ) := by rw [zpow_mul_zpow_of_pos hScalarCondition, zpow_mul_zpow_of_pos hScalarCondition]; norm_num

end ZeroEstimates.Field.Quantitative2.LowerBound.PowerArith

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairedCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (S : PairedCapData w sc g c σ₀ Nodes Grid N AlgNumbers C p)

set_option maxHeartbeats 800000 in
theorem gram_base_le_gram_add_error (ζ : ProjectiveFiltration (primeFrobeniusData p.1.P) (w.A.res p.1.P).M) (loNN HI : ℝ≥0) (baseAndLeftWeightMass hDigitSumMem : ℝ)
    (hIndexJ : S.SatisfiesCapBounds ζ loNN HI baseAndLeftWeightMass hDigitSumMem) (hBetaLe14 : g.β ≤ loNN) (hLoUpper2 : (loNN : ℝ) ≤ g.β * S.cardBound ^ 2)
    (hUnitEq5 : (loNN : ℝ) = S.E.frame4.betaScale2) (hUnitLeLo : (loNN : ℝ) ≤ S.E.lo) (hOneLeHI : 1 ≤ HI) (hHiLe5 : S.E.hi ≤ HI)
    (hHILe : (HI : ℝ) ≤ g.β * sc.T ^ 2) (hHILeCube : (HI : ℝ) ≤ g.β * S.cardBound ^ 3) (hHiLeCardLoHalf : (HI : ℝ) ≤ Fintype.card C * loNN / 2) :
    pairing2 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ pairing2 ζ S.E.currentChainFiltration + S.cardBound ^ (-31 : ℤ) := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨S.D.c₀⟩
  obtain ⟨hJNonneg, hNotConstant, hJ1, hJ2, hJoint, hFourAux⟩ := hIndexJ
  have hHundredLeCardBound : (100 : ℝ) ≤ S.cardBound := S.cardBound_ge_hundred
  have hCardBoundPos : 0 < S.cardBound := by linarith
  have hBetaPos : 0 < g.β := g.beta_pos
  have hOneLeT : (1 : ℝ) ≤ sc.T := by rw [S.T_eq]; exact one_le_pow₀ (by linarith)
  have hOneLeBeta : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := S.E.hGood14
    exact (one_le_pow₀ hOneLeT).trans h3
  have hLoNonneg : (0 : ℝ) ≤ loNN := loNN.2
  have hHiNonneg : (0 : ℝ) ≤ HI := HI.2
  have hLoPos : 0 < loNN := by
    have : (0 : ℝ) < loNN := lt_of_lt_of_le hBetaPos hBetaLe14
    exact_mod_cast this
  have hHiPos : 0 < HI := lt_of_lt_of_le one_pos hOneLeHI
  have hDeltaCoeEq : ((S.δ : ℝ≥0) : ℝ) = S.cardBound ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hδ1 : S.δ ≤ 1 := by
    have : S.cardBound ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    exact Real.toNNReal_le_one.2 this
  have hErrorNonneg : 0 ≤ S.capRadius := by unfold capRadius; positivity
  have ho₁ : (0 : ℝ) ≤ S.cardBound ^ (-200 : ℤ) := by positivity
  have hOffsetEq : S.E.o = 20 * g.β * S.cardBound ^ (-600 : ℤ) := by
    unfold CapData.o; rw [S.T_eq, PowerArith.pow_thirty_zpow]; norm_num
  have hCardBoundEstimate := PowerArith.mul_neg_zpow_add_le_neg_zpow hHundredLeCardBound
  have hPowNeg143LeNeg142 : S.cardBound ^ (-143 : ℤ) ≤ S.cardBound ^ (-142 : ℤ) := PowerArith.zpow_le_zpow_of_one_le (by linarith) (by norm_num)
  have hPowNeg198LeNeg142 : S.cardBound ^ (-198 : ℤ) ≤ S.cardBound ^ (-142 : ℤ) := PowerArith.zpow_le_zpow_of_one_le (by linarith) (by norm_num)
  have e2 : S.cardBound ^ 2 * S.cardBound ^ (-145 : ℤ) = S.cardBound ^ (-143 : ℤ) := by
    rw [← zpow_natCast, PowerArith.zpow_mul_zpow_of_pos hCardBoundPos]; norm_num
  have hExpEqPow2 : S.cardBound ^ 3 * S.cardBound ^ (-145 : ℤ) = S.cardBound ^ (-142 : ℤ) := by
    rw [← zpow_natCast, PowerArith.zpow_mul_zpow_of_pos hCardBoundPos]; norm_num
  have hSqMulPowNeg200 : S.cardBound ^ 2 * S.cardBound ^ (-200 : ℤ) = S.cardBound ^ (-198 : ℤ) := by
    rw [← zpow_natCast, PowerArith.zpow_mul_zpow_of_pos hCardBoundPos]; norm_num
  have hErrorEq : S.capRadius = g.β * S.cardBound ^ (-140 : ℤ) := rfl
  have hinj : Function.Injective S.E.point2 := fun a b h => S.E.inj (OnePoint.coe_injective h)
  obtain ⟨modelToPoint, hleft⟩ : ∃ modelToPoint : OnePoint (algClosureZMod p.1.P) → C, ∀ v, modelToPoint (S.E.point2 v) = v :=
    ⟨Function.invFun S.E.point2, Function.leftInverse_invFun hinj⟩
  set V : Finset (OnePoint (algClosureZMod p.1.P)) := Finset.univ.image S.E.point2 with hVDef
  have hInftyNotMemV : (OnePoint.infty : OnePoint (algClosureZMod p.1.P)) ∉ V := by
    simp [hVDef, CapData.point2]
  have hcard : V.card = Fintype.card C := by
    rw [hVDef, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have hHiLeHalfCardMulLo : (HI : ℝ) ≤ V.card * loNN / 2 := by rw [hcard]; exact hHiLeCardLoHalf
  have hoff : ∀ v v', S.E.frame4.τ • S.D.ul v ≠ (S.E.cur.cN v' : 𝓞 L) := by
    intro v v'; have := S.E.off v v'; rwa [S.hCoeffEq23] at this
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := by
    intro v
    have hH := S.E.houseBound3 v
    rw [S.hCoeffEq23] at hH
    have hHouseNonneg : 0 ≤ NumberField.house (S.D.ul v : L) := NumberField.house_nonneg _
    have hHundredLeT2 : (100 : ℝ) ≤ sc.T := by
      rw [S.T_eq]; exact hHundredLeCardBound.trans (le_self_pow₀ (by linarith) (by norm_num))
    have hOneLeTPow : 1 ≤ sc.T ^ 62 := one_le_pow₀ hOneLeT
    have h1 : 1 + NumberField.house (S.D.ul v : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 63 = sc.T * sc.T ^ 62 := by ring
      rw [this]; nlinarith
    have h2 : Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ 63 * Real.log sc.T := by
      have e : Real.log (sc.T ^ 63) = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by linarith) h1
    have h3 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos (show 0 < sc.T by linarith); linarith
    nlinarith
  have hCombinedErrorLe : 20 * (g.β * S.cardBound ^ (-600 : ℤ)) + g.β * S.cardBound ^ (-142 : ℤ) ≤ g.β * S.cardBound ^ (-140 : ℤ) := by
    have := mul_le_mul_of_nonneg_left hCardBoundEstimate hBetaPos.le
    linarith
  have hBetaPowNeg143LeNeg142 : g.β * S.cardBound ^ (-143 : ℤ) ≤ g.β * S.cardBound ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left hPowNeg143LeNeg142 hBetaPos.le
  have hBetaPowNeg198LeNeg142 : g.β * S.cardBound ^ (-198 : ℤ) ≤ g.β * S.cardBound ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left hPowNeg198LeNeg142 hBetaPos.le
  have hBetaPowNeg600Nonneg : 0 ≤ g.β * S.cardBound ^ (-600 : ℤ) := by positivity
  have hBetaPowNeg142Nonneg : 0 ≤ g.β * S.cardBound ^ (-142 : ℤ) := by positivity
  have hx0 : 0 ≤ norm2 (w.restrictValue p (S.us S.D.c₀)) := dist_nonneg
  have hs := PowerArith.mul_pow_thirty_neg_eight_le hHundredLeCardBound hx0 S.norm_sq_scaled_le
  have hNormSqLeControlAddError : norm2 S.E.currentChainFiltration ^ 2 ≤ S.baseNormSq + S.cardBound ^ (-200 : ℤ) := by
    obtain ⟨V₀, hVAux, hpr, hHouseYBound⟩ := S.update_spec S.D.c₀
    have h := S.E.normSq_coord_le_of_good (S.D.ul S.D.c₀) (hoff S.D.c₀) (hh S.D.c₀) V₀ hVAux hpr _ hHouseYBound
    rw [S.T_eq] at h
    unfold PairedCapData.baseNormSq PairedCapData.u
    linarith
  have hAggregateNonneg : 0 ≤ S.E.hDigitSumMem := by
    unfold CapData.hDigitSumMem totalWeight5
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hFs : ∀ z ∈ V, S.E.residuePartitionElement S.E.Y ⊞₂ (fun z => S.E.residuePartitionElement fun o => (S.E.shiftedX (modelToPoint z) o, S.E.frame4.T₀ o)) z =
      w.restrictValue p (S.B.top w.W) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact SplitUniformization.uniformization_add_eq_reduced_top S v
  have hΦ : ∀ z ∈ V, norm2 ((fun z => S.Φ (modelToPoint z)) z) ^ 2 = S.hPhiControl := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, PairedCapData.Φ, PairedCapData.hPhiControl, S.reduced_first_norm_eq_base v]
  have hu : ∀ z ∈ V, norm2 ((fun z => S.u (modelToPoint z)) z) ^ 2 = S.baseNormSq := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, PairedCapData.u, PairedCapData.baseNormSq, S.reduced_second_norm_eq_base v]
  have he : ∀ z ∈ V, pairing2 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ pairing2 ((fun z => S.Φ (modelToPoint z)) z) ((fun z => S.u (modelToPoint z)) z) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, PairedCapData.Φ, PairedCapData.u]
    exact le_of_eq (S.inner_eq_integral_mul v).symm
  have hInfinityDiffLower : -S.capRadius ≤ ProjectiveFiltration.localPairing OnePoint.infty (HI • S.E.residuePartitionElement S.E.Y) S.E.currentChainFiltration - S.E.currentChainFiltration.degree4 := by
    have h := S.E.localPairing_infty_lower HI hOneLeHI hHiLe5 hHILe
    have : (0 : ℝ) ≤ HI * S.E.hDigitSumMem := mul_nonneg hHiNonneg hAggregateNonneg
    rw [hErrorEq]
    linarith
  have hPointwiseLower : ∀ z ∈ V, (loNN : ℝ) * baseAndLeftWeightMass - S.capRadius ≤
      ProjectiveFiltration.localPairing z (loNN • (fun z => S.E.residuePartitionElement fun o => (S.E.shiftedX (modelToPoint z) o, S.E.frame4.T₀ o)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact hJ2 v
  have hControlLower : ∀ z ∈ V, (loNN : ℝ) * S.baseNormSq - S.capRadius ≤
      ProjectiveFiltration.localPairing z (loNN • (fun z => S.E.residuePartitionElement fun o => (S.E.shiftedX (modelToPoint z) o, S.E.frame4.T₀ o)) z) S.E.currentChainFiltration := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    have h := S.E.localPairing_root_lower v loNN hUnitLeLo
    have h1 : (loNN : ℝ) * S.baseNormSq ≤ loNN * (S.E.baseAndLeftWeightMass + S.tolerance2) := mul_le_mul_of_nonneg_left S.mass_le_one hLoNonneg
    have h2 : (loNN : ℝ) * S.tolerance2 ≤ g.β * S.cardBound ^ 2 * S.cardBound ^ (-145 : ℤ) :=
      mul_le_mul hLoUpper2 S.hErrorBound14 S.hErrorNonneg20 (by positivity)
    rw [mul_assoc, e2] at h2
    rw [hErrorEq]
    linarith
  have hDeltaScaledLower : ∀ z ∈ V, ((S.δ * loNN : ℝ≥0) : ℝ) * S.hPhiControl - S.capRadius ≤
      ProjectiveFiltration.localPairing z ((S.δ * loNN) • (fun z => S.Φ (modelToPoint z)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact hJoint v
  have hModelPointLower : ∀ z ∈ V, (loNN : ℝ) * S.baseNormSq - S.capRadius ≤ ProjectiveFiltration.localPairing z (loNN • (fun z => S.u (modelToPoint z)) z) S.E.currentChainFiltration := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    obtain ⟨V₁, hV₁, hProjection, hHouseYBound2⟩ := S.update_spec v
    have h := S.E.localPairing_lower_of_good (S.D.ul v) (hoff v) (hh v) v (by rw [S.hCoeffEq23]) V₁ hV₁ hProjection (S.us v) hHouseYBound2 loNN hUnitEq5.le
    rw [S.reduced_second_norm_eq_base v, S.T_eq] at h
    have h3 : (loNN : ℝ) * ((norm2 (w.restrictValue p (S.us S.D.c₀)) + 1) * (S.cardBound ^ 30) ^ (-8 : ℤ)) ≤
        g.β * S.cardBound ^ 2 * S.cardBound ^ (-200 : ℤ) := mul_le_mul hLoUpper2 hs (by positivity) (by positivity)
    rw [mul_assoc, hSqMulPowNeg200] at h3
    unfold PairedCapData.baseNormSq PairedCapData.u
    rw [hErrorEq]
    linarith
  have hScaledGramLower : -(HI : ℝ) * S.baseNormSq - S.capRadius ≤ HI * pairing2 S.E.currentChainFiltration (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) (w.restrictValue p (S.B.neg2 w.W))) := by
    have hB' : S.B.Is fun o => (S.E.frame4.X o, S.E.frame4.T₀ o, S.E.Y o) := by
      rw [S.X_eq, S.hTZeroEq, S.hYEq10]; exact S.hB
    have h := S.E.gram_coord_lower_bound S.B hB'
    have h1 := mul_le_mul_of_nonneg_left h hHiNonneg
    have hm := mul_le_mul_of_nonneg_left S.moments_le_norm_sq_scaled hHiNonneg
    have hOffsetNonneg : 0 ≤ S.E.o := by rw [hOffsetEq]; positivity
    have hr : (HI : ℝ) / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ hHILe (by positivity)
    have h2 : (HI : ℝ) * (S.E.o / (g.β * sc.T ^ 2)) ≤ S.E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right hOffsetNonneg hr
    have h3 : (HI : ℝ) * S.tolerance2 ≤ g.β * S.cardBound ^ 3 * S.cardBound ^ (-145 : ℤ) :=
      mul_le_mul hHILeCube S.hErrorBound14 S.hErrorNonneg20 (by positivity)
    rw [mul_assoc, hExpEqPow2] at h3
    unfold PairedCapData.baseNormSq PairedCapData.u
    rw [hErrorEq]
    linarith
  have key := ZeroEstimates.Field.LowerBound.gram_comparison_over_finite_points (K := algClosureZMod p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V hInftyNotMemV hq loNN HI S.δ
    hLoPos hHiPos hHiLeHalfCardMulLo hδ hδ1 hErrorNonneg ho₁ (T := w.restrictValue p (S.B.top w.W)) (T' := w.restrictValue p (S.B.neg2 w.W))
    (hVal9 := S.E.residuePartitionElement S.E.Y) S.hFiltrationLe (fun z => S.E.residuePartitionElement fun o => (S.E.shiftedX (modelToPoint z) o, S.E.frame4.T₀ o))
    (fun z => S.Φ (modelToPoint z)) (fun z => S.u (modelToPoint z)) hFs baseAndLeftWeightMass hDigitSumMem S.hPhiControl S.baseNormSq (pairing2 (S.Φ S.D.c₀) (S.u S.D.c₀)) hΦ hu he
    (ξ := ζ) (η := S.E.currentChainFiltration) hJNonneg S.E.hasFiniteDegree hNotConstant hNormSqLeControlAddError hJ1 hInfinityDiffLower hPointwiseLower hControlLower hDeltaScaledLower hModelPointLower hFourAux hScaledGramLower
  rw [hDeltaCoeEq, hErrorEq] at key
  have hnum := combined_error_le_zpow_neg31 (nN := S.hPhiControl) (baseNormSq := S.baseNormSq) hHundredLeCardBound hOneLeBeta hBetaLe14 (sq_nonneg _) S.norm_sq_pulled_le (sq_nonneg _) S.norm_sq_scaled_le
  refine key.trans ?_
  show pairing2 ζ S.E.currentChainFiltration + S.cardBound ^ (-40 : ℤ) * (S.hPhiControl + S.baseNormSq) / 2 + 12 * (g.β * S.cardBound ^ (-140 : ℤ)) / ((S.cardBound ^ (-40 : ℤ)) ^ 2 * loNN) +
    2 * S.cardBound ^ (-200 : ℤ) / S.cardBound ^ (-40 : ℤ) ≤ pairing2 ζ S.E.currentChainFiltration + S.cardBound ^ (-31 : ℤ)
  linarith

end PairedCapData

end ZeroEstimates.Field.Quantitative2.LowerBound
