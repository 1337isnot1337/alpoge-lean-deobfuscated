/- Reading edition
Uses balanced modular addition and a single coordinate distance estimate to approximate a
modulus change of stacked families by the stack for capped profiles.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.S.StackedModulusChangeControl
public import P.Zeta.W.WeightSplittingAssembly
public import P.Zeta.L.LowerPartCutOutBound
public import P.Zeta.R.ResidualCutOutComparison
public import P.Zeta.T.ThresholdResidualDistance
public import P.Zeta.L.LowerUpperSplitComparison
public import P.Zeta.L.LowerComponentProjection
public import P.Zeta.B.BoxCombinationEstimates
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ModulusChangeEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem balanced_add_lifted_residue (q q' : ℕ) [NeZero q] [NeZero q'] :
    isBalancedMap (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {p : ZMod q × ZMod q' // p.1 + ((p.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem combined_distance_le_third_tolerance {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) {dA d D' : ℝ} (hDALe2 : dA ≤ 2 * lowDigitSum sc 2) (hPowDvdPow : 0 ≤ d)
    (hDPrimeNonneg : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 +
      4 * lowDigitSum sc 2 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2) + 4 * lowDigitSum sc 2 ^ 2) :
    dA + d ≤ lowDigitSum sc 3 := by
  have hTLower : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTLower
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTLower
  set u : ℝ := sc.T ^ (1 / 5400 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hOneLeT (by norm_num)
  have hu0 : 0 < u := by linarith
  have hTRpowEqUPow : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 5400) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    ring
  have hε : lowDigitSum sc 2 = (u ^ 600)⁻¹ := by
    rw [← hTRpowEqUPow, ← Real.rpow_neg hTPos.le]
    unfold lowDigitSum
    norm_num
  have hLowDigitSumEqInvPow : lowDigitSum sc 3 = (u ^ 200)⁻¹ := by
    rw [← hTRpowEqUPow, ← Real.rpow_neg hTPos.le]
    unfold lowDigitSum
    norm_num
  have hTHundredthEqUPow : sc.T ^ (1 / 100 : ℝ) = u ^ 54 := by
    rw [← hTRpowEqUPow]
    norm_num
  have hTEqUPow : sc.T = u ^ 5400 := by
    rw [← hTRpowEqUPow]
    norm_num
  have hSixLeUPow : (6 : ℝ) ≤ u ^ 73 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (u ^ 73) ^ 74 ≤ 6 ^ 74 := pow_le_pow_left₀ (by positivity) hlt.le 74
    have h2 : u ^ 5400 ≤ (u ^ 73) ^ 74 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h3 : (6 : ℝ) ^ 74 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hTLtSelf : sc.T < sc.T :=
      calc sc.T = u ^ 5400 := hTEqUPow
        _ ≤ (u ^ 73) ^ 74 := h2
        _ ≤ 6 ^ 74 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := hTLower
    exact lt_irrefl _ hTLtSelf
  have hLowDigitLower : 6 * (u ^ 273)⁻¹ ≤ lowDigitSum sc 3 := by
    rw [hLowDigitSumEqInvPow, show u ^ 273 = u ^ 200 * u ^ 73 by ring, mul_inv]
    have ha : 0 < (u ^ 200)⁻¹ := by positivity
    have hb : u ^ 73 * (u ^ 73)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hInvUPowPos : 0 < (u ^ 73)⁻¹ := by positivity
    have hSixInvUPowLeOne : 6 * (u ^ 73)⁻¹ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hSixLeUPow hInvUPowPos.le]
    nlinarith [mul_le_mul_of_nonneg_left hSixInvUPowLeOne ha.le]
  set ε := lowDigitSum sc 2 with hEpsDef
  set k : ℝ := (u ^ 273)⁻¹ with hk
  have hKPos : 0 < k := by positivity
  have hKLeOne : k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have huPowOne : 1 ≤ u ^ 54 := one_le_pow₀ hu1
  have hs : sc.T ^ (1 / 100 : ℝ) * ε = k ^ 2 := by
    rw [hTHundredthEqUPow, hε, hk]
    field_simp
  have hEpsMulUPowEqKSq : ε * u ^ 54 = k ^ 2 := by rw [← hs, hTHundredthEqUPow, mul_comm]
  have hEpsLeKSq : ε ≤ k ^ 2 := by
    rw [← hEpsMulUPowEqKSq]
    exact le_mul_of_one_le_right hε0 huPowOne
  have hKSqLeOne : k ^ 2 ≤ 1 := by nlinarith
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 2 * u ^ 54 := by
    have hDPrimeSqLeUPowSq : D' ^ 2 ≤ (u ^ 54) ^ 2 := pow_le_pow_left₀ hDPrimeNonneg (by rwa [hTHundredthEqUPow] at hD') 2
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ √((2 * u ^ 54) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hs]
          nlinarith [mul_le_mul huPowOne huPowOne zero_le_one (by linarith)]
      _ = 2 * u ^ 54 := Real.sqrt_sq (by positivity)
  have h4 : 4 * ε * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 8 * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * ε)
    nlinarith [this, hEpsMulUPowEqKSq]
  have hε2 : ε ^ 2 ≤ k ^ 2 := by nlinarith
  have hdSqLe : d ^ 2 ≤ (4 * k) ^ 2 := by
    have e1 : (4 * k) ^ 2 = 16 * k ^ 2 := by ring
    rw [e1]
    linarith [hd, h4, hε2, hs]
  have hDLeFourK : d ≤ 4 * k := (pow_le_pow_iff_left₀ hPowDvdPow (by positivity) two_ne_zero).mp hdSqLe
  have hKSqLeK : k ^ 2 ≤ k := by nlinarith
  linarith

theorem change_modulus_cell_distance_bound {sc : InfiniteDepthScaling} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : sc.T⁻¹ ≤ θ) (hThetaLeOne : θ ≤ 1) (hT : isAdmissible2 sc)
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (ballData : w.VanishingWeights sc Q a) (stepFamily2 : w.VanishingWeights sc Q fun m μ => min (a m μ) θ)
    (hVanishSub : w.VanishingWeights sc Q fun m μ => a m μ - θ) (hVanishHalf : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • a))
    (hVanishHalfMin : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)))
    (hVanishHalfSub : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ)))
    (hVanishMinBig : w.VanishingWeights sc Q₂ fun m μ => min (a m μ) θ)
    {ζ : CellStableFamily w sc q a} {hLower7 : CellStableFamily w sc q fun m μ => min (a m μ) θ}
    {upperFamily : CellStableFamily w sc q' fun m μ => a m μ - θ} {residualFamily : CellStableFamily w sc q fun m μ => a m μ - θ}
    {hFamilyLeft : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • a)}
    {hFamilyRight : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))}
    {hFamilyAux3 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ))}
    (hζ : CellApproximationBounds ζ) (hLowerApprox2 : CellApproximationBounds hLower7) (hRangeAux3 : CellApproximationBounds upperFamily) (hResidualFamily : CellApproximationBounds residualFamily) (hFamilyBound4 : CellApproximationBounds hFamilyLeft)
    (hFamilyBoundAux : CellApproximationBounds hFamilyRight) (hFamilyProps : CellApproximationBounds hFamilyAux3) {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'}
    (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (stabilizerProj Z (cut2 w.A.toEquivariantModel 2
        (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • partitionValue w.A.toEquivariantModel X' ⊞₂
          (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X'))) (hLower7.Y Z) ≤
      lowDigitSum sc 3 := by
  have hU : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V →
      Uniform2 fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) :=
    nondegenerate_comp_balanced (balanced_add_lifted_residue q q')
  have hF : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (V o).1 :=
    nondegenerate_comp_balanced fst_isBalanced
  have hS : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (V o).2 :=
    nondegenerate_comp_balanced snd_isBalanced
  let sh : ZMod q × ZMod q' → ZMod q := fun p => p.1 + ((p.2.val : ℕ) : ZMod q)
  let y₀ : StructuralData w (ZMod q × ZMod q') := reweight θ Prod.snd (ζ.toStructuralData.comap2 sh hU)
  let y₁ : StructuralData w (ZMod q × ZMod q') := reweight θ Prod.snd (hLower7.toStructuralData.comap2 sh hU)
  let y₂ : StructuralData w (ZMod q × ZMod q') := residualFamily.toStructuralData.comap2 sh hU
  let fstFamily : StructuralData w (ZMod q × ZMod q') := reweight θ Prod.snd (hLower7.toStructuralData.comap2 Prod.fst hF)
  let y₂' : StructuralData w (ZMod q × ZMod q') := upperFamily.toStructuralData.comap2 Prod.snd hS
  have hsum : ControlledApprox y₀ (add y₁ y₂) (2 * lowDigitSum sc 2) := fun W hW =>
    ProductInterpolation.full_split_dist_le_two_lowDigitSum (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ hLogQBound4 hq ballData stepFamily2 hVanishSub hVanishHalf
      hVanishHalfMin hVanishHalfSub hζ hLowerApprox2 hResidualFamily hFamilyBound4 hFamilyBoundAux hFamilyProps hW
  have hg₁ : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd y₁) fstFamily (lowDigitSum sc 2) := fun W hW =>
    ProductInterpolation.lower_cutOut_dist_le_lowDigitSum (Z := fun o => (W o).1) (X' := fun o => (W o).2) hThetaLeOne hT hQ hLogQBound4 hq stepFamily2 hQ₂
      hLogQTwoLe hVanishMinBig hLowerApprox2 hW
  have hg₂ : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd y₂) y₂' (lowDigitSum sc 2) := fun W hW =>
    ProductInterpolation.residual_cutOut_dist_upper_le (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ hLogQBound4 hq hVanishSub hResidualFamily hRangeAux3 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (fstFamily.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 :=
    ProductInterpolation.dist_sq_residual_threshold_le hθ hThetaLeOne hT hQ hLogQBound4 hq ballData stepFamily2 hVanishSub hVanishHalf hQ₂ hLogQTwoLe hVanishMinBig hLowerApprox2 hResidualFamily hRangeAux3 hFamilyBound4 hIndep
  have hLiftedDistLe : dist (fstFamily.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    ProductInterpolation.lower_shift_dist_upper_le hThetaLeOne hT hQ hLogQBound4 hq stepFamily2 hVanishSub hLowerApprox2 hRangeAux3 hIndep
  have hTNonneg : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hLowDigitSumNonneg2 : 0 ≤ lowDigitSum sc 2 := Real.rpow_nonneg hTNonneg _
  have hs0 : 0 ≤ sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 := mul_nonneg (Real.rpow_nonneg hTNonneg _) hLowDigitSumNonneg2
  have hmid := DigitLift.dist_sq_add_cut_le hLowDigitSumNonneg2 hs0 hg₁ hg₂ hIndep hd
  have hA := ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd hsum _ hIndep
  have hAddYEqLowerY : stabilizerProj Z ((add fstFamily y₂').Y fun o => (Z o, X' o)) = hLower7.Y Z :=
    ProductInterpolation.proj_lower_box_sum_eq_lower (θ := θ) hLower7 upperFamily hIndep
  have hnum := combined_distance_le_third_tolerance hT hA dist_nonneg dist_nonneg hLiftedDistLe hmid
  have hlip := TowerApproximation.dist_proj_le2 Z ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o))
    ((add fstFamily y₂').Y fun o => (Z o, X' o))
  rw [hAddYEqLowerY] at hlip
  exact hlip.trans ((dist_triangle _ _ _).trans hnum)

end ZetaTheory.PrimePowerApproximation.ModulusChangeEstimates

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem controlled_approx_change_modulus_stack : ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → isAdmissible2 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, CellStableFamily w sc (q α) (a α)) (hLower7 : ∀ α, CellStableFamily w sc (q α) fun m μ => min (a α m μ) θ)
      (upperFamily : ∀ α, CellStableFamily w sc (q' α) fun m μ => a α m μ - θ)
      (residualFamily : ∀ α, CellStableFamily w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, CellApproximationBounds (ζ α)) → (∀ α, CellApproximationBounds (hLower7 α)) → (∀ α, CellApproximationBounds (upperFamily α)) → (∀ α, CellApproximationBounds (residualFamily α)) →
    ∀ (hFamilyLeft : ∀ α, CellStableFamily w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (hFamilyRight : ∀ α, CellStableFamily w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (hFamilyAux3 : ∀ α, CellStableFamily w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, CellApproximationBounds (hFamilyLeft α)) → (∀ α, CellApproximationBounds (hFamilyRight α)) → (∀ α, CellApproximationBounds (hFamilyAux3 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.VanishingWeights sc (Q α) (a α)) ∧ Nonempty (w.VanishingWeights sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.VanishingWeights sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.VanishingWeights sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    ControlledApprox (changeModulus θ q' (StructuralData.stack fun α => (ζ α).toStructuralData)) (StructuralData.stack fun α => (hLower7 α).toStructuralData)
      (lowDigitSum sc 3 * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hθ hThetaLeOne hT _ ζ hLower7 upperFamily residualFamily hζ hLowerApprox2 hRangeAux3 hResidualFamily hFamilyLeft hFamilyRight hFamilyAux3 hFamilyBound4 hFamilyBoundAux hFamilyProps
    hq hQ hLogQBound4 hIndexJ hHalfVanish Q₂ _ hQ₂ hLogQTwoLe hTileExists
  have hLowDigitSumNonneg : 0 ≤ lowDigitSum sc 3 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hStackControlledApprox : ControlledApprox (changeModulus θ q' (StructuralData.stack fun α => (ζ α).toStructuralData)) (StructuralData.stack fun α => (hLower7 α).toStructuralData)
      (√(∑ _α : σ, lowDigitSum sc 3 ^ 2)) := by
    refine ProductInterpolation.changeModulus_stack_controlled_of_dist θ (e := fun _ => lowDigitSum sc 3) (fun _ => hLowDigitSumNonneg) (fun α Z X' hIndep => ?_)
    obtain ⟨ballData, stepFamily2, hVanishSub⟩ := hIndexJ α
    obtain ⟨hVanishHalf, hVanishHalfMin, hVanishHalfSub⟩ := hHalfVanish α
    exact ModulusChangeEstimates.change_modulus_cell_distance_bound hθ hThetaLeOne hT (hq α) (hQ α) (hLogQBound4 α) (hQ₂ α) (hLogQTwoLe α) ballData.some stepFamily2.some hVanishSub.some
      hVanishHalf.some hVanishHalfMin.some hVanishHalfSub.some (hTileExists α).some (hζ α) (hLowerApprox2 α) (hRangeAux3 α) (hResidualFamily α) (hFamilyBound4 α) (hFamilyBoundAux α)
      (hFamilyProps α) hIndep
  intro X hX
  refine (hStackControlledApprox X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hLowDigitSumNonneg]
  ring

end ZetaTheory.PrimePowerApproximation
