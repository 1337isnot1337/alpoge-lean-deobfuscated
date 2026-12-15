/- Reading edition
Derives a bound for a refined setup when x exceeds an explicit function of log Q, using a
theta conjugation lower bound from the height transfer site.
-/

module

public import P.Zeta.T.ThetaConjugationLowerBounds
public import P.Zeta.P.PairingStabilityUnderPerturbation
public import P.Zeta.Z.ZeroMassChoicesBySupportSplit
public import P.Zeta.O.OutputMomentsAndNormBounds
public import P.Zeta.S.SetupWeightAndMassIdentities
public import P.Zeta.A.AsymptoticPrimeSumAndHeightBounds
public import P.Zeta.C.ConjugateQuotientBudget
public import P.Zeta.C.CrossFieldPropertiesStatement
public import P.Zeta.A.AsymptoticWeightedNormEstimate
public import P.Zeta.S.SetupPairingLowerBound
public import P.Zeta.S.SupportSplitPairingBounds
public import P.Zeta.J.JointOutputGramBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ThetaConjugationSetup

set_option maxHeartbeats 800000 in
theorem setup_bound_of_theta_conjugation {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
    (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (primitiveElementBound : 1 ≤ bound5)
    (hx : (99 + 18 * Real.log Q) ^ 2 ≤ Support2.x)
    (hμ : (ImportedHeightTransferSite.exists_theta_conjugation_lower_bound (L := L)).choose * Support2.w.supportedSet * R.Z ^ 20 * Real.log (R.Z ^ 20 *
        (1 + doubleLowerThreshold R.chain2 R.supp + Support2.a₀ * Support2.x ^ 5 * Real.sqrt Support2.I) /
          (Support2.x * (1 + doubleLowerThreshold R.chain2 R.supp))⁻¹) ^ 2 + 10 ≤ Support2.h)
    (hWidthLower3 : ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p ≤ Support2.a₀ * Support2.x ^ 2)
    (hLogSum8 : ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p = Real.log Q)
    (hem : ∑ ν : Fin Support2.N, dampedMass (Real.log Support2.x) (R.S (.inl ν)) = ∑ b, dampedMass (Real.log Support2.x) (Support2.stepFiber b))
    (v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L)
    (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q')
    (hSumBound36 : ∀ p ∈ R.attachedLargePrimeSupport,
      ∑ b, (((R.L' p).A : ℝ) * totalWeightSum Support2.exponentBound ((R.L' p).weight3 (v p b)) + (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b)) -
          (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ≤
        (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)))
    (hgq : ∀ p ∈ R.attachedSuppAtQ,
      ∑ ν : Fin Support2.N, (R.r' * Support2.a₀ * dampedMass (Real.log Support2.x) (R.S (.inl ν)) -
          Support2.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
          Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) ≤
        (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)))
    (hcc : ∀ p ∈ R.attachedLargePrimeSupport,
      (R.chain2 p.1).b (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) ≤
          ∑ b, ((R.L' p).A : ℝ) * totalWeightSum Support2.exponentBound ((R.L' p).weight3 (v p b)) + Support2.scaledWeightPerPrime p.1 * R.entropyBudget2 +
            (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ∧
        Support2.scaledWeightPerPrime p.1 * R.entropyBudget2 - (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ≤
          (R.chain2 p.1).b (R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)))
    (hAgree2 : ∀ p ∈ R.attachedSuppAtQ, Support2.twiceSquareScale * R.entropyBudget2 - Support2.twiceSquareScale * Support2.x ^ (-8 : ℝ) ≤
      (R.chain2 p.1).b (R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)))
    (hGramLe9 : pairing2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) (R.jointCoordinatePartition X blockPoints) ≤ R.entropyBudget2 + Support2.I * Support2.x ^ (-9 : ℝ))
    (hm1 : (R.gatheredBoxSum X).mean2 = 0) (hOneLeMSq : (R.coordinatePartition X blockPoints).mean2 = 0) (hMomentZero4 : (R.jointCoordinatePartition X blockPoints).mean2 = 0)
    (hmLe7 : ∀ p : R.supp, (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints).mean2 = 0)
    (hn1 : norm2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ^ 2 ≤ Support2.I * Support2.x ^ 4)
    (hWeightedSumBound3 : ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) +
        ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * norm2 (R.hPart2 X blockPoints) ≤ Support2.a₀ * Support2.x ^ 5 * Real.sqrt Support2.I)
    (yp hChainAux y2 : Support2.w.W.M.F)
    (hyp : Support2.w.IsRat yp (R.Z ^ 20) (Support2.D + Support2.I * Support2.h))
    (hMomentZero : norm2 (fixedProj yp) ≤ (Support2.x * (1 + doubleLowerThreshold R.chain2 R.supp))⁻¹)
    (hYpDist : dist yp (R.gatheredBoxSum X) ≤ Support2.x ^ (-11 : ℝ) * Real.sqrt (Support2.x * Support2.I) * Real.log Support2.x)
    (hyA : Support2.w.IsRat hChainAux (R.Z ^ 20) (Support2.h / Support2.x))
    (hYANorm : norm2 (fixedProj hChainAux) ≤ (Support2.x * (1 + doubleLowerThreshold R.chain2 R.supp))⁻¹)
    (hYAApprox : dist hChainAux (R.coordinatePartition X blockPoints) ≤ (R.sc'.T)⁻¹)
    (hy2 : Support2.w.IsRat y2 (R.Z ^ 20) (Support2.h / Support2.x))
    (hyTwo : norm2 (fixedProj y2) ≤ (Support2.x * (1 + doubleLowerThreshold R.chain2 R.supp))⁻¹)
    (hY2Dist : dist y2 ((Support2.x ^ 10).toNNReal • R.jointCoordinatePartition X blockPoints) ≤ (R.sc'.T)⁻¹) :
    ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * ∑ b, (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) ≤
      Support2.D - R.r' * Real.log Q * Support2.a₀ * ∑ b, dampedMass (Real.log Support2.x) (Support2.stepFiber b) +
        Real.log Q / 2 * Support2.a₀ * (∑ ν : Fin Support2.N, ∑ τ,
          ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
        Support2.I * Support2.a₀ / (3 * Real.sqrt Support2.x) := by
  classical
  obtain ⟨-, hChoiceSpec⟩ := (ImportedHeightTransferSite.exists_theta_conjugation_lower_bound (L := L)).choose_spec
  have hFiveLeQ2 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hFiveLeQ
  have hLogQPos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hx1 : 1 ≤ Support2.x := le_trans (by nlinarith) hx
  have hx0 : 0 < Support2.x := by linarith
  have hI : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hOneLeZ : 1 ≤ R.Z := le_trans (by norm_num) R.hundred_le
  have hh : 1 ≤ Support2.h := le_trans (one_le_pow₀ hOneLeZ) R.hZPowLeH
  have ha₀ : Support2.a₀ = Support2.h * Support2.x := rfl
  have hwt : ∀ p : Place2 L, 0 ≤ Support2.w.logPrimeWeight p := fun p =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hΘ : 0 ≤ doubleLowerThreshold R.chain2 R.supp :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (R.chain2 p).residue_count_nonneg
  have hT : Support2.x ^ 6 ≤ R.sc'.T := by
    have hSetNonempty : R.suppAtQ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, Finset.sum_empty] at hLogSum8
      linarith
    obtain ⟨p, hp⟩ := hSetNonempty
    have hPAux := (R.hPlanWithinBounds p (Finset.mem_filter.1 hp).1).2.1
    have hXPowSixLeZ : Support2.x ^ 6 ≤ R.Z := by
      have h1 : Support2.x ^ (6 : ℝ) ≤ Support2.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.ha0_2])
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le)
      have h4 : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
      nlinarith [R.hZLower]
    calc Support2.x ^ 6 ≤ R.Z := hXPowSixLeZ
      _ = R.Z ^ 1 := (pow_one _).symm
      _ ≤ R.Z ^ bound5 := pow_le_pow_right₀ hOneLeZ primitiveElementBound
      _ ≤ R.sc'.T := hPAux
  have hAZeroNonneg : 0 ≤ Support2.a₀ := by rw [ha₀]; exact mul_nonneg (by linarith) hx0.le
  have h0 : (0 : ℝ) ≤ Support2.h := by linarith
  have hIMulHNonneg : 0 ≤ (Support2.I : ℝ) * Support2.h := mul_nonneg (by linarith) h0
  set Θ := doubleLowerThreshold R.chain2 R.supp with hThetaEq3
  set W := Support2.a₀ * Support2.x ^ 5 * Real.sqrt Support2.I with hCast2
  set δ₀ := (Support2.x * (1 + Θ))⁻¹ with hDeltaEq8
  have hOneAddThetaPos : 0 < 1 + Θ := by linarith
  have hDeltaZeroPos : 0 < δ₀ := inv_pos.2 (mul_pos hx0 hOneAddThetaPos)
  have hWNonneg : 0 ≤ W := mul_nonneg (mul_nonneg hAZeroNonneg (pow_nonneg hx0.le 5)) (Real.sqrt_nonneg _)
  have hU := R.large_union_atSpecial_eq_supp
  have hD := R.disjoint_large_atSpecial
  have hUnionEqTheta : doubleLowerThreshold R.chain2 (R.largePrimeSupport ∪ R.suppAtQ) = Θ := by rw [hU]
  have hDeltaUnionLeOne : 20 * δ₀ * (1 + doubleLowerThreshold R.chain2 (R.largePrimeSupport ∪ R.suppAtQ)) ≤ 1 := by
    have e : δ₀ * (1 + Θ) = Support2.x⁻¹ := by
      rw [hDeltaEq8, mul_inv, mul_assoc, inv_mul_cancel₀ hOneAddThetaPos.ne', mul_one]
    rw [hUnionEqTheta, mul_assoc, e, ← div_eq_mul_inv, div_le_one hx0]
    nlinarith
  have hPartEqSmul : R.hPart2 X blockPoints = Support2.twiceSquareScale.toNNReal • R.jointCoordinatePartition X blockPoints := rfl
  have hFirstMomentZero5 : (R.hPart2 X blockPoints).mean2 = 0 := by rw [hPartEqSmul, AuxiliaryTheory.Filtration2.degree_smul, hMomentZero4, mul_zero]
  have hDistEq5 : ∀ p ∈ R.attachedLargePrimeSupport, dist ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) ImportedChain.o =
      norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) := by
    intro p _
    have h0 := (R.chain2 p.1).stageFactor.dist_center_origin (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)
    rw [ZeroEstimates.centered_of_first_moment_zero (hmLe7 p)] at h0
    exact h0
  have hDistEqNormFromZero : ∀ p : Place2 L, dist ((R.chain2 p).nu2 (R.hPart2 X blockPoints)) ImportedChain.o = norm2 (R.hPart2 X blockPoints) := by
    intro p
    have h0 := (R.chain2 p).stageFactor.dist_center_origin (R.hPart2 X blockPoints)
    rw [ZeroEstimates.centered_of_first_moment_zero hFirstMomentZero5] at h0
    exact h0
  have hWeightedDistSumLeW : ∑ p ∈ R.largePrimeSupport ∪ R.suppAtQ, Support2.w.logPrimeWeight p * dist ((R.fullChoice v X blockPoints).n p) ImportedChain.o ≤ W := by
    have e1 : ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * dist ((R.fullChoice v X blockPoints).n p.1) ImportedChain.o =
        ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * dist ((R.fullChoice v X blockPoints).n p) ImportedChain.o :=
      R.sum_attached_large_prime_support (fun p => Support2.w.logPrimeWeight p * dist ((R.fullChoice v X blockPoints).n p) ImportedChain.o)
    have e2 : ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * dist ((R.fullChoice v X blockPoints).n p.1) ImportedChain.o =
        ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * dist ((R.fullChoice v X blockPoints).n p) ImportedChain.o :=
      R.sum_attachedAtSpecial_eq (fun p => Support2.w.logPrimeWeight p * dist ((R.fullChoice v X blockPoints).n p) ImportedChain.o)
    have hFirstSubtypeSumEq : ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * dist ((R.fullChoice v X blockPoints).n p.1) ImportedChain.o =
        ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.fullChoice v X blockPoints).n p.1 = (R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) from
          R.localPoint_of_large v X blockPoints p (R.lt_of_mem_attachedLarge hp), hDistEq5 p hp]
    have hSecondSubtypeSumEq : ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * dist ((R.fullChoice v X blockPoints).n p.1) ImportedChain.o =
        ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * norm2 (R.hPart2 X blockPoints) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.fullChoice v X blockPoints).n p.1 = (R.chain2 p.1).nu2 (R.hPart2 X blockPoints) from
          R.localPoint_of_eq_special v X blockPoints p (R.eq_of_mem_attachedAtSpecial hp), hDistEqNormFromZero p.1]
    calc ∑ p ∈ R.largePrimeSupport ∪ R.suppAtQ, Support2.w.logPrimeWeight p * dist ((R.fullChoice v X blockPoints).n p) ImportedChain.o
        = ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * dist ((R.fullChoice v X blockPoints).n p) ImportedChain.o +
          ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * dist ((R.fullChoice v X blockPoints).n p) ImportedChain.o := Finset.sum_union hD
      _ = _ := congrArg₂ (· + ·) (e1.symm.trans hFirstSubtypeSumEq) (e2.symm.trans hSecondSubtypeSumEq)
      _ ≤ W := hWeightedSumBound3
  obtain ⟨p₁, p₂, -, hp₂, hPFirstAux, hPSecondAux, ha, hb, hc⟩ := hChoiceSpec Support2.w.toLocalExpansionData Support2.w.supportedSet Support2.w.m0 Support2.w.growthBound4 R.cp R.chain2
    (R.fullChoice v X blockPoints) (R.truncatedChoice v X blockPoints) R.largePrimeSupport R.suppAtQ hD (by rw [hU]; rfl) (by rw [hU]; rfl)
    (fun p hp => R.truncatedChoice_atSpecial v X blockPoints hp) (fun p hp => R.truncatedChoice_large v X blockPoints hp)
    yp hChainAux y2 (R.Z ^ 20) (Support2.D + Support2.I * Support2.h) (Support2.h / Support2.x) (Support2.h / Support2.x) δ₀ W
    (one_le_pow₀ hOneLeZ) hyp hyA hy2 hMomentZero hYANorm hyTwo hDeltaZeroPos hDeltaUnionLeOne hWNonneg hWeightedDistSumLeW
  rw [hUnionEqTheta] at hPFirstAux hPSecondAux ha hc
  set μ := (ImportedHeightTransferSite.exists_theta_conjugation_lower_bound (L := L)).choose * Support2.w.supportedSet * R.Z ^ 20 *
    Real.log (R.Z ^ 20 * (1 + Θ + W) / δ₀) ^ 2 + 10 with hMuDef
  set n := (R.fullChoice v X blockPoints).n with hn
  have hWeightedBSum : ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
        (R.chain2 p).b p₁ (n p)) +
      ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
        ((R.chain2 p).b p₂ (n p) - (R.chain2 p).b y2 (n p))) ≤
      Support2.D + Support2.I * Support2.h + Support2.h / Support2.x + Support2.h / Support2.x + 2 * μ := by
    rw [Finset.sum_union hD] at ha
    have e1 : ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
          (R.chain2 p).b p₁ (n p)) =
        ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p)) -
          ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * (R.chain2 p).b p₁ (n p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
          ((R.chain2 p).b p₂ (n p) - (R.chain2 p).b y2 (n p))) =
        ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p)) -
          ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * (R.chain2 p).b p₂ (n p) +
          ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * (R.chain2 p).b y2 (n p) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith only [ha, hb, hc, e1, e2]
  have hDistSumNonneg : 0 ≤ 2 * dist yp (R.gatheredBoxSum X) + 2 * dist hChainAux (R.coordinatePartition X blockPoints) + dist p₁ (yp ⊞₂ hChainAux) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((Support2.x ^ 10).toNNReal • R.jointCoordinatePartition X blockPoints) := by positivity
  set E := 2 * dist yp (R.gatheredBoxSum X) + 2 * dist hChainAux (R.coordinatePartition X blockPoints) + dist p₁ (yp ⊞₂ hChainAux) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((Support2.x ^ 10).toNNReal • R.jointCoordinatePartition X blockPoints) with hEDef11
  have hSumDiff2 : ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * ∑ b, (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) -
        3 * (Support2.I + 1) * Support2.x ^ (-8 : ℝ) * ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p -
        E * ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) ≤
      ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
        (R.chain2 p).b p₁ (n p)) := by
    have eA : ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * Support2.scaledWeightPerPrime p.1 = ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p :=
      R.sum_attached_large_prime_support (fun p => Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p)
    have eT : ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * ((R.chain2 p.1).b yp (n p.1) + (R.chain2 p.1).b hChainAux (n p.1) -
          (R.chain2 p.1).b p₁ (n p.1)) =
        ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
          (R.chain2 p).b p₁ (n p)) :=
      R.sum_attached_large_prime_support (fun p => Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) - (R.chain2 p).b p₁ (n p)))
    have s1 : ∑ p ∈ R.attachedLargePrimeSupport, (Support2.w.logPrimeWeight p.1 * ∑ b, (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) -
          3 * (Support2.I + 1) * Support2.x ^ (-8 : ℝ) * (Support2.w.logPrimeWeight p.1 * Support2.scaledWeightPerPrime p.1) -
          E * (Support2.w.logPrimeWeight p.1 * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints))) =
        ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * ∑ b, (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) -
          3 * (Support2.I + 1) * Support2.x ^ (-8 : ℝ) * ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p -
          E * ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) := by
      rw [← eA]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.attachedLargePrimeSupport, (Support2.w.logPrimeWeight p.1 * ∑ b, (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) -
          3 * (Support2.I + 1) * Support2.x ^ (-8 : ℝ) * (Support2.w.logPrimeWeight p.1 * Support2.scaledWeightPerPrime p.1) -
          E * (Support2.w.logPrimeWeight p.1 * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints))) ≤
        ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * ((R.chain2 p.1).b yp (n p.1) + (R.chain2 p.1).b hChainAux (n p.1) -
          (R.chain2 p.1).b p₁ (n p.1)) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) := R.localPoint_of_large v X blockPoints p (R.lt_of_mem_attachedLarge hp)
    rw [hnp]
    have hvol : (R.chain2 p.1).volume3 ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) = 0 :=
      ((R.chain2 p.1).stageFactor.center_properties _ (R.hPart2 X blockPoints)).2.1
    have hpc := PairingPerturbation.pairing_add_defect_lower_bound (R.chain2 p.1) (yp := yp) (yh := R.gatheredBoxSum X) (hChainAux := hChainAux) (fa := R.coordinatePartition X blockPoints)
      (p₁ := p₁) hvol
    rw [hDistEq5 p hp] at hpc
    obtain ⟨hc1, hCcRight⟩ := hcc p hp
    have hg := hSumBound36 p hp
    rw [Finset.sum_add_distrib] at hg
    have hPointAux := normOf_nonneg (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)
    have hDistSumMulBound : (2 * dist yp (R.gatheredBoxSum X) + 2 * dist hChainAux (R.coordinatePartition X blockPoints) + dist p₁ (yp ⊞₂ hChainAux)) *
        norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) ≤ E * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) := by
      refine mul_le_mul_of_nonneg_right ?_ hPointAux
      rw [hEDef11]
      linarith only [dist_nonneg (x := p₂) (y := p₁ ⊞₂ y2), dist_nonneg (x := y2) (y := (Support2.x ^ 10).toNNReal • R.jointCoordinatePartition X blockPoints)]
    have inner : ∑ b, (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) - 3 * (Support2.I + 1) * Support2.x ^ (-8 : ℝ) * Support2.scaledWeightPerPrime p.1 -
        E * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) ≤
        (R.chain2 p.1).b yp ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) +
          (R.chain2 p.1).b hChainAux ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) -
          (R.chain2 p.1).b p₁ ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) := by
      linarith only [hg, hc1, hCcRight, hpc, hDistSumMulBound]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  set G := ∑ ν : Fin Support2.N, (R.r' * Support2.a₀ * dampedMass (Real.log Support2.x) (R.S (.inl ν)) -
      Support2.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) with hGEq2
  set errTerm := Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) + Support2.twiceSquareScale * Support2.x ^ (-8 : ℝ) + Support2.twiceSquareScale * (Support2.I * Support2.x ^ (-9 : ℝ)) +
      Support2.twiceSquareScale * (Support2.I * Support2.x ^ 4 * (Support2.x ^ 10)⁻¹ / 2) with hDeltaDef4
  have hScaleNonneg : 0 ≤ Support2.twiceSquareScale := mul_nonneg (by positivity) hAZeroNonneg
  have ht : ((Support2.twiceSquareScale.toNNReal : ℝ≥0) : ℝ) = Support2.twiceSquareScale := Real.coe_toNNReal _ hScaleNonneg
  have hXPowTenPos : 0 < Support2.x ^ 10 := pow_pos hx0 10
  have hCoeXPowTen : (((Support2.x ^ 10).toNNReal : ℝ≥0) : ℝ) = Support2.x ^ 10 := Real.coe_toNNReal _ hXPowTenPos.le
  have hρ : 0 < (Support2.x ^ 10).toNNReal := Real.toNNReal_pos.2 hXPowTenPos
  have hnq : norm2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ^ 2 / (2 * Support2.x ^ 10) ≤ Support2.I * Support2.x ^ 4 * (Support2.x ^ 10)⁻¹ / 2 := by
    calc _ ≤ Support2.I * Support2.x ^ 4 / (2 * Support2.x ^ 10) := div_le_div_of_nonneg_right hn1 (by positivity)
      _ = _ := by ring
  have hip : Support2.twiceSquareScale * (pairing2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) (R.jointCoordinatePartition X blockPoints) + norm2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ^ 2 / (2 * Support2.x ^ 10)) ≤
      Support2.twiceSquareScale * (R.entropyBudget2 + Support2.I * Support2.x ^ (-9 : ℝ) + Support2.I * Support2.x ^ 4 * (Support2.x ^ 10)⁻¹ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hGramLe9, hnq]) hScaleNonneg
  have hPartNormEq : norm2 (R.hPart2 X blockPoints) = Support2.twiceSquareScale * norm2 (R.jointCoordinatePartition X blockPoints) := by rw [hPartEqSmul, normOf_smul, ht]
  have hMainIneq : Real.log Q * (G - errTerm) - E * ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * norm2 (R.hPart2 X blockPoints) ≤
      ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
        ((R.chain2 p).b p₂ (n p) - (R.chain2 p).b y2 (n p))) := by
    have hWeightSumEqLogQ : ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 = Real.log Q := (R.sum_attachedAtSpecial_eq fun p => Support2.w.logPrimeWeight p).trans hLogSum8
    have eT : ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * ((R.chain2 p.1).b yp (n p.1) + (R.chain2 p.1).b hChainAux (n p.1) -
          ((R.chain2 p.1).b p₂ (n p.1) - (R.chain2 p.1).b y2 (n p.1))) =
        ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
          ((R.chain2 p).b p₂ (n p) - (R.chain2 p).b y2 (n p))) :=
      R.sum_attachedAtSpecial_eq (fun p => Support2.w.logPrimeWeight p * ((R.chain2 p).b yp (n p) + (R.chain2 p).b hChainAux (n p) -
        ((R.chain2 p).b p₂ (n p) - (R.chain2 p).b y2 (n p))))
    have s1 : ∑ p ∈ R.attachedSuppAtQ, (Support2.w.logPrimeWeight p.1 * (G - errTerm) - E * (Support2.w.logPrimeWeight p.1 * norm2 (R.hPart2 X blockPoints))) =
        Real.log Q * (G - errTerm) - E * ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * norm2 (R.hPart2 X blockPoints) := by
      rw [← hWeightSumEqLogQ]
      simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.attachedSuppAtQ, (Support2.w.logPrimeWeight p.1 * (G - errTerm) - E * (Support2.w.logPrimeWeight p.1 * norm2 (R.hPart2 X blockPoints))) ≤
        ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * ((R.chain2 p.1).b yp (n p.1) + (R.chain2 p.1).b hChainAux (n p.1) -
          ((R.chain2 p.1).b p₂ (n p.1) - (R.chain2 p.1).b y2 (n p.1))) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.chain2 p.1).nu2 (R.hPart2 X blockPoints) := R.localPoint_of_eq_special v X blockPoints p (R.eq_of_mem_attachedAtSpecial hp)
    rw [hnp, hPartNormEq]
    have hg := hgq p hp
    have hc := hAgree2 p hp
    have hpq := PairingPerturbation.pairing_defect_scaled_point_lower (R.chain2 p.1) (yp := yp) (yh := R.gatheredBoxSum X) (hChainAux := hChainAux) (fa := R.coordinatePartition X blockPoints)
      (F := R.jointCoordinatePartition X blockPoints) (p₁ := p₁) (p₂ := p₂) (y₂ := y2) Support2.twiceSquareScale.toNNReal (Support2.x ^ 10).toNNReal hρ hm1 hOneLeMSq hMomentZero4 hp₂
    rw [← hEDef11, ht, hCoeXPowTen, ← hPartEqSmul] at hpq
    have inner : G - errTerm - E * (Support2.twiceSquareScale * norm2 (R.jointCoordinatePartition X blockPoints)) ≤
        (R.chain2 p.1).b yp ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) + (R.chain2 p.1).b hChainAux ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) -
          ((R.chain2 p.1).b p₂ ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) - (R.chain2 p.1).b y2 ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints))) := by
      linarith only [hg, hc, hpq, hip, hDeltaDef4]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  have hXNegEightEqInv : Support2.x ^ (-8 : ℝ) = (Support2.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hXNegNineEqInv : Support2.x ^ (-9 : ℝ) = (Support2.x ^ 9)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hXNegElevenEqInv : Support2.x ^ (-11 : ℝ) = (Support2.x ^ 11)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPowOneEight := ConjugateQuotientBudget.pow_mul_inv_pow_le_one2 hx1 (show 1 ≤ 8 by norm_num)
  have hPowThreeEight := ConjugateQuotientBudget.pow_mul_inv_pow_le_one2 hx1 (show 3 ≤ 8 by norm_num)
  have hPowThreeNine := ConjugateQuotientBudget.pow_mul_inv_pow_le_one2 hx1 (show 3 ≤ 9 by norm_num)
  have hPowSevenTen := ConjugateQuotientBudget.pow_mul_inv_pow_le_one2 hx1 (show 7 ≤ 10 by norm_num)
  have hPowEightEleven := ConjugateQuotientBudget.pow_mul_inv_pow_le_one2 hx1 (show 8 ≤ 11 by norm_num)
  have hHLeIH : Support2.h ≤ Support2.I * Support2.h := by linarith only [mul_le_mul_of_nonneg_right hI h0]
  have hScaledWeightSumLe : 3 * (Support2.I + 1) * Support2.x ^ (-8 : ℝ) * ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p ≤
      6 * Support2.I * Support2.h := by
    rw [hXNegEightEqInv]
    have hA : ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p ≤ Support2.h * Support2.x ^ 3 := by
      rw [ha₀] at hWidthLower3; linarith only [hWidthLower3]
    have hInvXPowEightNonneg : 0 ≤ (Support2.x ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 8)
    have hy : (Support2.x ^ 8)⁻¹ * ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p ≤ Support2.h := by
      linarith only [mul_le_mul_of_nonneg_left hA hInvXPowEightNonneg, mul_le_mul_of_nonneg_left hPowThreeEight h0]
    linarith only [mul_le_mul_of_nonneg_left hy (by linarith only [hI] : (0 : ℝ) ≤ 3 * (Support2.I + 1)),
      mul_le_mul_of_nonneg_right hI h0]
  have hLeSixIMulH : errTerm ≤ 6 * Support2.I * Support2.h := by
    rw [hDeltaDef4, hXNegEightEqInv, hXNegNineEqInv]
    unfold ZeroDensityData.twiceSquareScale
    rw [ha₀]
    linarith only [hHLeIH, mul_le_mul_of_nonneg_left hPowOneEight hIMulHNonneg, mul_le_mul_of_nonneg_left hPowThreeEight h0,
      mul_le_mul_of_nonneg_left hPowThreeNine hIMulHNonneg, mul_le_mul_of_nonneg_left hPowSevenTen hIMulHNonneg]
  have hSqrtIMulSelf : Real.sqrt Support2.I * Real.sqrt Support2.I = Support2.I := Real.mul_self_sqrt (by linarith)
  have hSqrtILe : Real.sqrt Support2.I ≤ Support2.I := by
    have : 1 ≤ Real.sqrt Support2.I := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hI
    nlinarith only [this, hSqrtIMulSelf]
  have hSqrtXLe : Real.sqrt Support2.x ≤ Support2.x := by
    have : 1 ≤ Real.sqrt Support2.x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    nlinarith only [this, Real.mul_self_sqrt hx0.le]
  have hLogXLeX : Real.log Support2.x ≤ Support2.x := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hx1
  have hInvPowNonneg : 0 ≤ (Support2.x ^ 11)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 11)
  have hDistMulWLeIH : dist yp (R.gatheredBoxSum X) * W ≤ Support2.I * Support2.h := by
    have e : dist yp (R.gatheredBoxSum X) ≤ (Support2.x ^ 11)⁻¹ * (Support2.x * Real.sqrt Support2.I) * Support2.x := by
      refine hYpDist.trans ?_
      rw [hXNegElevenEqInv, Real.sqrt_mul hx0.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSqrtXLe (Real.sqrt_nonneg _)) hInvPowNonneg)
        hLogXLeX hLogXNonneg (mul_nonneg hInvPowNonneg (mul_nonneg hx0.le (Real.sqrt_nonneg _)))
    calc dist yp (R.gatheredBoxSum X) * W ≤ (Support2.x ^ 11)⁻¹ * (Support2.x * Real.sqrt Support2.I) * Support2.x * W :=
          mul_le_mul_of_nonneg_right e hWNonneg
      _ = Support2.h * (Real.sqrt Support2.I * Real.sqrt Support2.I) * (Support2.x ^ 8 * (Support2.x ^ 11)⁻¹) := by rw [hCast2, ha₀]; ring
      _ ≤ Support2.h * Support2.I * 1 := by rw [hSqrtIMulSelf]; exact mul_le_mul_of_nonneg_left hPowEightEleven (mul_nonneg h0 (by linarith only [hI]))
      _ = Support2.I * Support2.h := by ring
  have hTi : (R.sc'.T)⁻¹ ≤ (Support2.x ^ 6)⁻¹ := inv_anti₀ (pow_pos hx0 6) hT
  have hDistSumLe : (dist hChainAux (R.coordinatePartition X blockPoints) + dist y2 ((Support2.x ^ 10).toNNReal • R.jointCoordinatePartition X blockPoints)) * W ≤ 2 * (Support2.I * Support2.h) := by
    calc _ ≤ (2 * (Support2.x ^ 6)⁻¹) * W := mul_le_mul_of_nonneg_right (by linarith only [hYAApprox, hY2Dist, hTi]) hWNonneg
      _ = 2 * Support2.h * Real.sqrt Support2.I * (Support2.x ^ 6 * (Support2.x ^ 6)⁻¹) := by rw [hCast2, ha₀]; ring
      _ = 2 * Support2.h * Real.sqrt Support2.I := by rw [mul_inv_cancel₀ (pow_ne_zero 6 hx0.ne'), mul_one]
      _ ≤ 2 * (Support2.I * Support2.h) := by linarith only [mul_le_mul_of_nonneg_left hSqrtILe h0]
  have hDistSumLeSixteen : (dist p₁ (yp ⊞₂ hChainAux) + dist p₂ (p₁ ⊞₂ y2)) * W ≤ 16 * (Support2.I * Support2.h) := by
    have hr : δ₀ / (1 + Θ + W) * W ≤ δ₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hOneAddThetaPos, hWNonneg])]
      linarith only [mul_nonneg hDeltaZeroPos.le hOneAddThetaPos.le]
    have hδ1 : δ₀ ≤ 1 := by
      rw [hDeltaEq8]
      exact inv_le_one_of_one_le₀ (by linarith only [hx1, mul_nonneg hx0.le hΘ])
    calc _ ≤ (16 * (δ₀ / (1 + Θ + W))) * W := mul_le_mul_of_nonneg_right (by linarith only [hPFirstAux, hPSecondAux]) hWNonneg
      _ ≤ 16 * 1 := by linarith only [hr, hδ1]
      _ ≤ 16 * (Support2.I * Support2.h) := by linarith only [mul_le_mul hI hh zero_le_one (by linarith only [hI] : (0 : ℝ) ≤ Support2.I)]
  have hESum : E * ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) +
      E * ∑ p ∈ R.attachedSuppAtQ, Support2.w.logPrimeWeight p.1 * norm2 (R.hPart2 X blockPoints) ≤ 22 * Support2.I * Support2.h := by
    have hScaledInequality := mul_le_mul_of_nonneg_left hWeightedSumBound3 hDistSumNonneg
    have hEWEq : E * W = 2 * (dist yp (R.gatheredBoxSum X) * W) +
        2 * ((dist hChainAux (R.coordinatePartition X blockPoints) + dist y2 ((Support2.x ^ 10).toNNReal • R.jointCoordinatePartition X blockPoints)) * W) +
        (dist p₁ (yp ⊞₂ hChainAux) + dist p₂ (p₁ ⊞₂ y2)) * W := by rw [hEDef11]; ring
    linarith only [hScaledInequality, hEWEq, hDistMulWLeIH, hDistSumLe, hDistSumLeSixteen]
  have hG : G = R.r' * Support2.a₀ * ∑ b, dampedMass (Real.log Support2.x) (Support2.stepFiber b) -
      Support2.a₀ / 2 * ∑ ν : Fin Support2.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    simp only [hGEq2, Finset.sum_sub_distrib, ← Finset.mul_sum, hem]
  have hfin := ConjugateQuotientBudget.quantitative_error_bound hh hI hLogQPos.le hx ha₀ hμ hWeightedBSum hSumDiff2 hMainIneq hScaledWeightSumLe hLeSixIMulH hESum
  rw [hG] at hfin
  linarith only [hfin]

end ThetaConjugationSetup

end ZetaTheory
