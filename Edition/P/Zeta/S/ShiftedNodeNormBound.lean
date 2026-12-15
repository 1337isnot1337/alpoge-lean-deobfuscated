/- Reading edition
Combines a layer lift bound with rpow arithmetic to show distances between shifted node
evaluations and partitions are bounded by C times a squared digit sum times card of wide
pairs.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.G.GramPairingAggregateBound
public import P.Zeta.B.BinomialShearDeterminant
public import P.Zeta.I.IndicatorStepFamily
public import P.Zeta.T.ThreeLevelErrorAssembly
public import P.Zeta.T.ThreePointAndCardinalityFacts
public import P.Zeta.L.LayerFamilyLiftExistence
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.C.ControlledApproximationStability
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.W.WeightedConeSumIdentities
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

private theorem rpow_mul_rpow_le {T a b c : ℝ} (hT : 1 ≤ T) (h : a + b ≤ c) : T ^ a * T ^ b ≤ T ^ c := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hT h

def shiftedNodeNormBound : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ →
    sc.T ^ C * smallModulus ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log smallModulus → radius3 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
        ∀ (v : Fin 3) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
          Uniform2 (fun o => (B' o, Z o)) →
            pairing2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o))) (partitionValue w.A.toEquivariantModel B') ≤ C * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ)

theorem shiftedNodeNormBound_holds : shiftedNodeNormBound := by
  obtain ⟨boundConstant, hK⟩ := averagedWeightProfile.exists_layer_lift_bound
  refine ⟨boundConstant, 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ hN hR hQLeAux hSecondAux hMulDet hScaledYBound hLoLeLog hLogUpper hLogExtra
    hQ0Valid hQMem14 hQUpper5 J hJSpec8 hZeta9 v B' Z hPrimeQ
  classical
  have hNondegenerateB : Uniform2 B' := ((nondegenerate_pair_iff (E := B') (E' := Z)).1 hPrimeQ).1
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hM : Fintype.card (GridParameters Φ β r) = 0 := Fintype.card_eq_zero
    have hH : H B' = 0 := by
      rw [entropy_eq_log_card_of_uniform hNondegenerateB, Fintype.card_pi]
      simp
    have h2 : norm2 (partitionValue w.A.toEquivariantModel B') ^ 2 = H B' := normFromZero_partitionElement_sq hNondegenerateB.1
    rw [hH] at h2
    have hn : dist (partitionValue w.A.toEquivariantModel B') 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    rw [dist_eq_zero.1 hn, inner_zero_right2, hM]
    simp
  have hScaleBounds : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hTenPowLeT : (10 : ℝ) ^ 5000 ≤ sc.T := hScaleBounds.1
  have hTGeOne : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTenPowLeT
  have hThousandLeT : (1000 : ℝ) ≤ sc.T := by
    refine le_trans ?_ hTenPowLeT
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hFourPowLe2 : (4 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 243).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTenPowLeT
  clear hTenPowLeT
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hTGeOne
  have hCardLeTPow : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hMLePow
  have hM1 : (1 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by exact_mod_cast Fintype.card_pos
  have hWideCardNonneg : (0 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by linarith
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hAuxWidthPos : (0 : ℝ) < smallModulus := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne smallModulus)
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hTGeOne
  have hQLeUpper : (Q : ℝ) ≤ modulus7 := by
    have h4 : (1 : ℝ) ≤ 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 := by
      have ha : (1 : ℝ) ≤ 4 ^ segmentDegree β r := one_le_pow₀ (by norm_num)
      have hb : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ segmentDegree β r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hOneLeTPowTen
    calc (Q : ℝ) = 1 * Q := by ring
      _ ≤ 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h4 hQPos.le
      _ ≤ modulus7 := hQLeAux
  have hScaledTPowLeQ : (smallModulus : ℝ) * sc.T ^ 10 ≤ Q := by
    have e : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
    have h : sc.T ^ (10 : ℝ) * smallModulus ≤ Q := hMulDet
    rw [e] at h
    rw [mul_comm]
    exact h
  have hQ0Le2 : (smallModulus : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hAuxWidthPos.le hOneLeTPowTen) hScaledTPowLeQ
  have hLogLeTPow : Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) := hLogUpper.trans hR.hUSLe
  have hLogQLeUS : Real.log Q ≤ US := (Real.log_le_log hQPos hQLeUpper).trans hLogUpper
  have hLogQLeRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := hLogQLeUS.trans hR.hUSLe
  have hLogQ0Le2 : Real.log smallModulus ≤ US := (Real.log_le_log hAuxWidthPos hQ0Le2).trans hLogQLeUS
  have hLogQNonneg : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hTenYPowTLeTauQ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY hTPos, mul_pos sc.tauPos hQPos]
  set ρ : ℝ≥0 := (shiftedLevelCount β r : ℝ≥0) with hRhoDef
  have hOneLeRho : (1 : ℝ) ≤ (ρ : ℝ) := by
    have : 1 ≤ shiftedLevelCount β r := by have := hN.one_le_r; unfold shiftedLevelCount; omega
    rw [hRhoDef]
    exact_mod_cast this
  have hRhoPos : (0 : ℝ) < (ρ : ℝ) := by linarith
  obtain ⟨weights, hNonempty⟩ := hK hN (hR.mono le_rfl) hLoLeLog hLogUpper J
  have hsup := hR.exists_good_modulus (indicatorStepFamily η r k₀) (indicatorStep_withinBounds η r k₀)
  obtain ⟨Js⟩ := hsup.1 Q hQMem14 hLogQLeUS
  obtain ⟨hSupportBound, -⟩ := hsup.2 smallModulus hQ0Valid hLogQ0Le2
  have hThreePointAbsLeTwo : ∀ u : ℤ, (some (threePoints v) : IntegralProjectivePoint) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : threePoints v = u := Option.some.inj hu
    subst hu'
    fin_cases v <;> simp [threePoints]
  have hIndexSumLeTPow : ((segmentDegree β r : ℕ) : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (BoxNormLower.wide_scale_parameters_card_lower_bounds (Φ := Φ) hN).2.trans hCardLeTPow
  have hWidePairBound : ∀ _ _ : GridParameters Φ β r, (3 : ℝ) ^ segmentDegree β r * (segmentDegree β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ modulus7 := by
    intro _ _
    have hThreePowLeFourPow : (3 : ℝ) ^ segmentDegree β r ≤ 4 ^ segmentDegree β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos : 0 ≤ ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hThreePowLeFourPow hpos]
  have hGradedFlagAux := GradedFlag.pushed_family_full_valuation (w := w) (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r)
    (Q := fun _ => modulus7) (Q' := fun _ => Q) (g := fun x => averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) hScaleBounds
    (some (threePoints v)) hThreePointAbsLeTwo (2 * r : ℝ≥0) hIndexSumLeTPow weights (fun x => (weights x).toBoundedStep) (fun x => (weights x).le_one) hWidePairBound
    (fun _ => hTenYPowTLeTauQ) (fun _ => hLogLeTPow) hCardLeTPow
  have hPrimeNondegenerate : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : SampleDomain → GridParameters Φ β r → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      pairing2 (GradedFlag.nodeFrameSum (w := w) P sc.n (GradedFlag.weightedRowProfile (2 * r : ℝ≥0)
               (fun x : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) E (some (threePoints v)))
               (partitionValue (w.core P).W' B') ≤
        (ρ : ℝ) * pairing2 (Cone.coneSum2 (w.sys P h7) sc.n (fun _ => (indicatorStepFamily η r k₀).toBoundedStep h η) E)
          (partitionValue (w.core P).W' B') + 0 * norm2 (partitionValue (w.core P).W' B') := by
    intro P _ h7 E hE
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hle : ∀ (φ : Φ × Fin (r + 1)) (i : Fin (segmentDegree β r + 1)) m μ,
        GradedFlag.weightedRowProfile (2 * r : ℝ≥0) (fun x : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ ≤
          (ρ • (indicatorStepFamily η r k₀).toBoundedStep h η) m μ := by
      intro φ i m μ
      have e1 := (averagedWeightProfile.graded_flag_segment_profile_eq hN hN.one_le_r (φ.2 : ℕ)).1
      have e2 := (averagedWeightProfile.graded_flag_segment_profile_eq hN hN.one_le_r (φ.2 : ℕ)).2
      have e : GradedFlag.weightedRowProfile (2 * r : ℝ≥0)
          (fun x : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ =
          ρ * (averagedWeightProfile h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ (φ.2 : ℕ)) (i : ℕ)).toBoundedStep h η m μ := by
        rw [show GradedFlag.weightedRowProfile (2 * r : ℝ≥0) (fun x : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ =
          GradedFlag.weightedRowProfile (Φ := Unit) (r := segmentDegree β r) (2 * r : ℝ≥0)
            (fun b => averagedWeightProfile.segmentStepProfile h η β r k₀ (φ.2 : ℕ) (b.2 : ℕ)) () from rfl, e1, e2]
        rfl
      rw [e]
      show ρ * _ ≤ ρ * _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [WeightSystem.toBoundedStep]
      split_ifs
      · exact averagedExcessFamily_eq hN.hKZeroNonpos hN.one_le_r hN.etaPos (φ, i) m _
      · exact le_rfl
    have hPrimeFlagAux := gram_nodeFrameSum_shear (w := w) P h7 sc.n
      (GradedFlag.weightedRowProfile (2 * r : ℝ≥0) (fun x : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (fun φ i => IsDecreasingProfile.smul (weights (φ, i)).toBoundedStep _) (Js.toBoundedStep.smul ρ) hle hE (threePoints v) hNondegenerateB.1
    have hm : Cone.coneSum2 (w.sys P h7) sc.n (fun _ => ρ • (indicatorStepFamily η r k₀).toBoundedStep h η) E =
        ρ • Cone.coneSum2 (w.sys P h7) sc.n (fun _ => (indicatorStepFamily η r k₀).toBoundedStep h η) E :=
      Cone.cone_sum_smul (w.sys P h7) (fun _ => Js.toBoundedStep) ρ hE
    rw [hm, inner_smul_left2] at hPrimeFlagAux
    linarith
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hLowDigitSumFiveEq : PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; congr 1; norm_num
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 243 : ℝ) := by
    have h1 : (4 : ℝ) ^ ((243 : ℕ) : ℝ) ≤ sc.T := by
      rw [Real.rpow_natCast]
      exact hFourPowLe2
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 243)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hDigitLe2 : PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 / 4 := by
    rw [hLowDigitSumFiveEq, Real.rpow_neg hTPos.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hD := GramAggregate.gram_bound_combination (w := w) hScaleBounds hCardLeTPow (fun _ : GridParameters Φ β r => Js) hSupportBound hScaledTPowLeQ hLogQLeRoot hScaledYBound
    hGradedFlagAux hLowDigitSumNonneg hDigitLe2 (by positivity : (0 : ℝ) ≤ (ρ : ℝ)) le_rfl hPrimeQ hPrimeNondegenerate
  set X : SampleDomain → WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q) := fun o => liftAdd (B' o) (Z o) with hXDef5
  have hX : Uniform2 X := NestedShiftDistance.nondegenerate_add_comp hPrimeQ (fun z α => ((z α).val : ZMod Q))
  set ξ := GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) weights)
    with hξ
  have hScaledXiApprox : ControlledApprox (coordinateSetoid (β := β) (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (ξ.smul ρ⁻¹)
      ((ρ⁻¹ : ℝ≥0) * ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)))) :=
    ControlledApprox.smul _ (GradedFlag.controlledApprox_pushed _ _ hNonempty)
  have hd := hScaledXiApprox X hX
  set F := partitionValue w.A.toEquivariantModel B' with hF
  have hn2 : norm2 F ^ 2 = H B' := normFromZero_partitionElement_sq hNondegenerateB.1
  have hH : H B' = Fintype.card (GridParameters Φ β r) * Real.log Q := by
    rw [entropy_eq_log_card_of_uniform hNondegenerateB, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ, Nat.cast_pow,
      Real.log_pow]
  have hNormFEqSqrt : norm2 F = Real.sqrt (Fintype.card (GridParameters Φ β r) * Real.log Q) := by
    rw [← hH, ← hn2, Real.sqrt_sq (normOf_nonneg _)]
  have L := MetricCone.inner_sub_le_norm_mul_dist F ((coordinateSetoid (β := β) (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y X)
    ((ξ.smul ρ⁻¹).Y X)
  rw [MetricCone.inner_comm F, MetricCone.inner_comm F] at L
  have L' := sub_le_iff_le_add'.mp L
  have hx₁ : pairing2 ((ξ.smul ρ⁻¹).Y X) F = ((ρ⁻¹ : ℝ≥0) : ℝ) * pairing2 (ξ.Y X) F := inner_smul_left2 _ _ _
  have hρr : ((ρ : ℝ≥0) : ℝ) = (shiftedLevelCount β r : ℝ) := by rw [hRhoDef]; simp
  have hdist : dist ((coordinateSetoid (β := β) (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y X)
      ((ξ.smul ρ⁻¹).Y X) ≤ PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    refine hd.trans (le_of_eq ?_)
    have hr0 : (shiftedLevelCount β r : ℝ) ≠ 0 := by rw [← hρr]; linarith
    rw [NNReal.coe_inv, hρr]
    field_simp
  set S := Real.sqrt (Fintype.card (GridParameters Φ β r) * Real.log Q) with hSEq3
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef
  set u := sc.T ^ (1 / 2000 : ℝ) with hu
  clear_value S
  clear_value M u
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg hTPos.le _
  have hu2 : u ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hSqrtMMulSelf : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hWideCardNonneg
  have hSqrtMNonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hOneLeSqrtM : 1 ≤ Real.sqrt M := by
    have h := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h
  have hSqrtMLeM : Real.sqrt M ≤ M := by
    calc Real.sqrt M = Real.sqrt M * 1 := by ring
      _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_left hOneLeSqrtM hSqrtMNonneg
      _ = M := hSqrtMMulSelf
  have hS0 : 0 ≤ S := by rw [hSEq3]; exact Real.sqrt_nonneg _
  have hSLeSqrtMMulU : S ≤ Real.sqrt M * u := by
    rw [hSEq3, ← Real.sqrt_sq hu0, ← Real.sqrt_mul hWideCardNonneg]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hLogQLeRoot.trans_eq hu2.symm) hWideCardNonneg)
  have hLowDigitSumSixSqEq : PrimePowerApproximation.lowDigitSum sc 6 ^ 2 = sc.T ^ (-(2 / 729 : ℝ)) := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    norm_num
  have hDigitSqNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := sq_nonneg _
  have f2 : PrimePowerApproximation.lowDigitSum sc 5 * u ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
    rw [hLowDigitSumFiveEq, hu, hLowDigitSumSixSqEq]; exact rpow_mul_rpow_le hTGeOne (by norm_num)
  have hULeDigitSqMulT : u ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * sc.T := by
    rw [hu, hLowDigitSumSixSqEq]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (-(2 / 729 : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)
      _ = sc.T ^ (-(2 / 729 : ℝ)) * sc.T := by rw [Real.rpow_add hTPos, Real.rpow_one]
  have hLowDigitSumOneEq : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; congr 1; norm_num
  have hLowDigitSumOneNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by rw [hLowDigitSumOneEq]; exact Real.rpow_nonneg hTPos.le _
  have hDigitMulULeDigitSq : PrimePowerApproximation.lowDigitSum sc 1 * u ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
    rw [hLowDigitSumOneEq, hu, hLowDigitSumSixSqEq]; exact rpow_mul_rpow_le hTGeOne (by norm_num)
  have hScaledETLeDigitSq : 1000 * sc.e * sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hScaleBounds.2.2
    have h0 : 1000 * sc.e ≤ sc.T * sc.T ^ (-20 : ℝ) := mul_le_mul hThousandLeT he sc.tPowInvPos.le hTPos.le
    have h1 : 1000 * sc.e * sc.T ≤ sc.T * sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right h0 hTPos.le
    have h2 : sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-18 : ℝ) := by
      rw [show sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) * sc.T ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hTPos, ← Real.rpow_add hTPos]
      norm_num
    rw [hLowDigitSumSixSqEq]
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)))
  have a1 : ((ρ⁻¹ : ℝ≥0) : ℝ) * (PrimePowerApproximation.lowDigitSum sc 5 * S) ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
    have hri : ((ρ⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv]; exact inv_le_one_of_one_le₀ hOneLeRho
    have hDigitMulSNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 * S := mul_nonneg hLowDigitSumNonneg hS0
    have c1 := mul_le_mul_of_nonneg_right hri hDigitMulSNonneg
    have b1 := mul_le_mul_of_nonneg_left hSLeSqrtMMulU hLowDigitSumNonneg
    have b2 : Real.sqrt M * (PrimePowerApproximation.lowDigitSum sc 5 * u) ≤ Real.sqrt M * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 :=
      mul_le_mul_of_nonneg_left f2 hSqrtMNonneg
    have hSqrtMDigitSqLe : Real.sqrt M * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 ≤ M * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := mul_le_mul_of_nonneg_right hSqrtMLeM hDigitSqNonneg
    linarith
  have a2 : Real.sqrt M / sc.T * S ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hTPos]
    have b1 := mul_le_mul_of_nonneg_left hSLeSqrtMMulU hSqrtMNonneg
    have b2 : Real.sqrt M * (Real.sqrt M * u) = M * u := by rw [← mul_assoc, hSqrtMMulSelf]
    have c := mul_le_mul_of_nonneg_left hULeDigitSqMulT hWideCardNonneg
    linarith
  have a3 : 1000 * sc.e * sc.T * M ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := mul_le_mul_of_nonneg_right hScaledETLeDigitSq hWideCardNonneg
  have hSDigitSqrtMLeDigitSqM : S * (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M) ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
    have b1 : S * (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M) ≤ Real.sqrt M * u * (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M) :=
      mul_le_mul_of_nonneg_right hSLeSqrtMMulU (mul_nonneg hLowDigitSumOneNonneg hSqrtMNonneg)
    have b2 : Real.sqrt M * u * (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M) = M * (PrimePowerApproximation.lowDigitSum sc 1 * u) := by
      linear_combination (u * PrimePowerApproximation.lowDigitSum sc 1) * hSqrtMMulSelf
    have c := mul_le_mul_of_nonneg_left hDigitMulULeDigitSq hWideCardNonneg
    linarith
  have hInvRhoGramLe : ((ρ⁻¹ : ℝ≥0) : ℝ) * pairing2 (ξ.Y X) F ≤
      ((ρ⁻¹ : ℝ≥0) : ℝ) * (PrimePowerApproximation.lowDigitSum sc 5 * S) + Real.sqrt M / sc.T * S + 1000 * sc.e * sc.T * M := by
    have h := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg (ρ⁻¹))
    have hr : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ) = 1 := by rw [NNReal.coe_inv]; exact inv_mul_cancel₀ hRhoPos.ne'
    calc ((ρ⁻¹ : ℝ≥0) : ℝ) * pairing2 (ξ.Y X) F ≤ _ := h
      _ = ((ρ⁻¹ : ℝ≥0) : ℝ) * (PrimePowerApproximation.lowDigitSum sc 5 * S) + (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (Real.sqrt M / sc.T * S) +
          (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (1000 * sc.e * sc.T * M) := by ring
      _ = _ := by rw [hr]; ring
  have hNormMulDist := mul_le_mul_of_nonneg_left hdist (normOf_nonneg F)
  rw [hNormFEqSqrt] at hNormMulDist L'
  rw [hx₁] at L'
  have hpos := mul_nonneg hDigitSqNonneg hWideCardNonneg
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates
