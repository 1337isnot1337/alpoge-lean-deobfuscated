/- Reading edition
Shows weight families scale by c ≤ 1, that scaling commutes with stacking, a low-digit-sum
inequality for admissible scales, and that a halved threshold lift of stacked good
families is controlled by stacked halves.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.R.RegularScalingApprox
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage.ScaledWeightStacking

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' Q : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]

def smulOfLeOne {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc Q a) (c : ℝ≥0) (hc : c ≤ 1) : w.VanishingWeights sc Q (c • a) where
  Y X := c • J.Y X
  eqv := (StructuralData.smul c J.toRationalApproximantFamily.toStructuralData).eqv
  mean := (StructuralData.smul c J.toRationalApproximantFamily.toStructuralData).mean
  fix := (StructuralData.smul c J.toRationalApproximantFamily.toStructuralData).fix
  approx X hX := w.pathApproximation_smul (J.approx X hX) hc (by linarith [sc.hundred_le_T, sc.threshold_le_half])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [ArithmeticModel.reduce_smul]
    show dist (c • w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n (fun m μ => c * a m μ) E) ≤ sc.e
    rw [w.cone_smul_profile P J.toBoundedStep c hE.1, MetricCone.dist_smul_smul]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  toBoundedStep := J.toBoundedStep.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [Pi.smul_apply, Pi.smul_apply, h0, _root_.smul_zero])
  hat := J.hat
  qCondition := J.qCondition

theorem smul_stack_apply_eq_stack_smul_apply (c : ℝ≥0) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, StructuralData w (Γ α))
    (X : SampleDomain → ∀ α, Γ α) : (StructuralData.smul c (StructuralData.stack F)).Y X = (StructuralData.stack fun α => StructuralData.smul c (F α)).Y X := by
  show c • coneSum Finset.univ (fun α => (F α).Y fun o => X o α) =
    coneSum Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold coneSum
  induction (Finset.univ : Finset σ).toList with
  | nil => exact MetricCone.smul_zero2 c
  | cons α l ih => rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, MetricCone.smul_box, ih]

theorem sqrt_sum_const_sq (e : ℝ) (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem three_lowDigitSum_two_add_three_le_four (hT : isAdmissible2 sc) : 3 * lowDigitSum sc 2 + lowDigitSum sc 3 ≤ lowDigitSum sc 4 := by
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  have hTPos8 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have h23 : lowDigitSum sc 2 ≤ lowDigitSum sc 3 := by
    unfold lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hTwoPowLe : (2 : ℝ) ^ 81 ≤ sc.T := le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 81)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTPos4
  have h4 : (4 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 81) := by
    have hRpowEq : ((2 : ℝ) ^ 81) ^ ((2 : ℝ) / 81) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← hRpowEq]
    exact Real.rpow_le_rpow (by positivity) hTwoPowLe (by norm_num)
  have hsplit : lowDigitSum sc 3 = lowDigitSum sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ := by
    unfold lowDigitSum
    rw [← Real.rpow_neg hTPos8.le, ← Real.rpow_add hTPos8]
    norm_num
  have hDigitPos : (0 : ℝ) < lowDigitSum sc 4 := by unfold lowDigitSum; positivity
  have hinv : (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have h3 : lowDigitSum sc 3 ≤ lowDigitSum sc 4 / 4 := by
    rw [hsplit]
    calc lowDigitSum sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ lowDigitSum sc 4 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hinv hDigitPos.le
      _ = lowDigitSum sc 4 / 4 := by ring
  linarith

theorem thresholdLift_stack_controlled_approx {a : σ → ℕ → ℝ → ℝ≥0} (hT : isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, CellStableFamily w sc (q α) (a α)) (ζ' : ∀ α, CellStableFamily w sc (q' α) (a α)) (hζ : ∀ α, CellApproximationBounds (ζ α))
    (hζ' : ∀ α, CellApproximationBounds (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.VanishingWeights sc (Q α) (a α))
    (hWeights3 : ∀ α, w.VanishingWeights sc (q α) (a α)) (hWeightsPrime : ∀ α, w.VanishingWeights sc (q' α) (a α)) :
    ControlledApprox (thresholdLift (1 / 2) q' (TransferCertificate.add (StructuralData.scaledPartitionFamily (1 / 2)) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ α).toStructuralData))))
      (StructuralData.box (StructuralData.scaledPartitionFamily (1 / 2)) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ' α).toStructuralData)))
      (lowDigitSum sc 4 * √(Fintype.card σ)) := by
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  have hTPos8 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT5
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]; norm_num
  have hThreeQuarterLe : (3 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_div]; norm_num
  have hTInvLeHalf : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [hc]
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTPos4
    calc (sc.T)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have hSmulSplit : ∀ α, (3 / 4 : ℝ≥0) • a α = (1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α) := fun α => by
    funext m μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← NNReal.coe_inj]
    push_cast
    ring
  have hHalfWeightsUpper : ∀ α, w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • a α) := fun α => smulOfLeOne (_J α) _ hc1
  have hThreeQuarterWeightsUpper : ∀ α, w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    hSmulSplit α ▸ smulOfLeOne (_J α) _ hThreeQuarterLe
  have hHalfWeights : ∀ α, w.VanishingWeights sc (q α) ((1 / 2 : ℝ≥0) • a α) := fun α => smulOfLeOne (hWeights3 α) _ hc1
  have hThreeQuarterWeights : ∀ α, w.VanishingWeights sc (q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    hSmulSplit α ▸ smulOfLeOne (hWeights3 α) _ hThreeQuarterLe
  have hHalfWeightsPrime : ∀ α, w.VanishingWeights sc (q' α) ((1 / 2 : ℝ≥0) • a α) := fun α => smulOfLeOne (hWeightsPrime α) _ hc1
  have hThreeQuarterWeightsPrime : ∀ α, w.VanishingWeights sc (q' α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    hSmulSplit α ▸ smulOfLeOne (hWeightsPrime α) _ hThreeQuarterLe
  have hqLeQ : ∀ α, (q α : ℝ) ≤ Q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) (hQ α)
  have hqPrimeLe : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hT4Ge) (hq α)
  have hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (hqLeQ α)) (hLogQBound4 α)
  have hLogQPrimeLe : ∀ α, Real.log (q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (hqPrimeLe α)) (hlq α)
  have hqPrimeScaled : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (hqPrimeLe α) (by positivity)) (hQ α)
  choose hMax3 _ hHalfWeightSpec using fun α => exists_regular_of_approximant hT (hlq α) (hHalfWeights α)
  choose approxFamily _ hZetaMem4 using fun α => exists_regular_of_approximant hT (hlq α) (hThreeQuarterWeights α)
  choose targetFamilyPrime _ hZetaPrimeAux using fun α => exists_regular_of_approximant hT (hLogQPrimeLe α) (hHalfWeightsPrime α)
  choose approxFamilyPrime _ hApproxFamilyPrime using fun α => exists_regular_of_approximant hT (hLogQPrimeLe α) (hThreeQuarterWeightsPrime α)
  have hA := fun α => smul_regular_approx (1 / 2) (hQ α) (hLogQBound4 α) hT (_J α) (hHalfWeightsUpper α) (hThreeQuarterWeightsUpper α) (hZetaMem4 α) (hζ α) (hHalfWeightSpec α)
  have hA' := fun α => smul_regular_approx (1 / 2) (hqPrimeScaled α) (hLogQBound4 α) hT (_J α) (hHalfWeightsUpper α) (hThreeQuarterWeightsUpper α) (hApproxFamilyPrime α) (hζ' α) (hZetaPrimeAux α)
  have hDigitNonneg : 0 ≤ lowDigitSum sc 2 := by unfold lowDigitSum; positivity
  set E2 := (1 + ((1 / 2 : ℝ≥0) : ℝ)) * lowDigitSum sc 2 with hWithinBoundsSecond
  have hETwoNonneg : 0 ≤ E2 := by rw [hWithinBoundsSecond, hc]; positivity
  have hStackApprox : ControlledApprox (StructuralData.stack fun α => StructuralData.smul (1 / 2) (ζ α).toStructuralData) (StructuralData.stack fun α => (hMax3 α).toStructuralData)
      (E2 * √(Fintype.card σ)) := by
    have h := TransferCertificate.ControlledApprox.stack (e := fun _ => E2) hA
    beta_reduce at h
    rwa [sqrt_sum_const_sq E2 hETwoNonneg] at h
  have hStackApproxPrime : ControlledApprox (StructuralData.stack fun α => StructuralData.smul (1 / 2) (ζ' α).toStructuralData) (StructuralData.stack fun α => (targetFamilyPrime α).toStructuralData)
      (E2 * √(Fintype.card σ)) := by
    have h := TransferCertificate.ControlledApprox.stack (e := fun _ => E2) hA'
    beta_reduce at h
    rwa [sqrt_sum_const_sq E2 hETwoNonneg] at h
  have hB := thresholdLift_reweight_approx (q := q) (q' := q') (Q := Q) (a := fun α => (1 / 2 : ℝ≥0) • a α)
    (θ := 1 / 2) hTInvLeHalf hc1 hT hσ hMax3 targetFamilyPrime hHalfWeightSpec hZetaPrimeAux hq hQ hLogQBound4 hHalfWeightsUpper
  have hControlled : ControlledApprox (TransferCertificate.add (StructuralData.scaledPartitionFamily (1 / 2)) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ α).toStructuralData)))
      (reweight (1 / 2) id (StructuralData.stack fun α => (hMax3 α).toStructuralData)) (E2 * √(Fintype.card σ)) := by
    intro X hX
    have e1 : (TransferCertificate.add (StructuralData.scaledPartitionFamily (1 / 2)) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ α).toStructuralData))).Y X =
        (1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X ⊞₂ (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ α).toStructuralData)).Y X := rfl
    have e2 : (reweight (1 / 2) id (StructuralData.stack fun α => (hMax3 α).toStructuralData)).Y X =
        (StructuralData.stack fun α => (hMax3 α).toStructuralData).Y X ⊞₂ (1 / 2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X := rfl
    rw [e1, e2, box_comm ((StructuralData.stack fun α => (hMax3 α).toStructuralData).Y X)]
    refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
    rw [dist_self, zero_add, smul_stack_apply_eq_stack_smul_apply]
    exact hStackApprox X hX
  intro V hV
  have hV2 : Uniform2 fun o => (V o).2 := nondegenerate_snd_of_pair (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
  have h1 := PrimePowerApproximation.ControlledApprox.thresholdLift (q' := q') (1 / 2) hControlled V hV
  have h2 := hB V hV
  have h3 : dist ((StructuralData.box (StructuralData.scaledPartitionFamily (1 / 2)) (StructuralData.stack fun α => (targetFamilyPrime α).toStructuralData)).Y V)
      ((StructuralData.box (StructuralData.scaledPartitionFamily (1 / 2)) (StructuralData.smul (1 / 2) (StructuralData.stack fun α => (ζ' α).toStructuralData))).Y V) ≤
        E2 * √(Fintype.card σ) := by
    have hBoxEq : ∀ (y : StructuralData w (∀ α, ZMod (q' α))),
        (StructuralData.box (StructuralData.scaledPartitionFamily (1 / 2)) y).Y V =
          (StructuralData.scaledPartitionFamily (1 / 2) : StructuralData w (∀ α, ZMod (q α))).Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) :=
      fun _ => rfl
    rw [hBoxEq, hBoxEq]
    refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
    rw [dist_self, zero_add, smul_stack_apply_eq_stack_smul_apply, dist_comm]
    exact hStackApproxPrime _ hV2
  have hs := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hE := three_lowDigitSum_two_add_three_le_four hT
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ E2 * √(Fintype.card σ) + lowDigitSum sc 3 * √(Fintype.card σ) + E2 * √(Fintype.card σ) := by
      gcongr
    _ = (3 * lowDigitSum sc 2 + lowDigitSum sc 3) * √(Fintype.card σ) := by rw [hWithinBoundsSecond, hc]; ring
    _ ≤ lowDigitSum sc 4 * √(Fintype.card σ) := mul_le_mul_of_nonneg_right hE hs

end ZetaTheory.DefectVanishesOn.HalfThresholdStage.ScaledWeightStacking
