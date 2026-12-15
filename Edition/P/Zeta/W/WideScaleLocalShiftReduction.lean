/- Reading edition
States and proves a reduction bounding a transformed stack of vanishing-weight families
against a local unit family, using monotonicity lemmas and an injective-shift comparison
estimate.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.T.TruncatedTableComparison
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.CoordinateTransformWittInputs
public import P.Zeta.T.ThreePointCombinationMonotonicity
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.Zeta.A.ApproximationAdditivityAndConeReduction
public import P.Zeta.B.BalancedStackFilteredShift
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.Zeta.S.StackedFamilyScaleBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WideScaleStackReduction

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.PartitionPath

def WideScaleLocalShiftBound : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q Q₂ : ℕ} [NeZero modulus7] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → h * sc.T ^ 2 * Q₂ ≤ Q → radius3 ≤ Real.log modulus7 →
    Real.log modulus7 ≤ US → 2 * Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → radius3 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      Le liftAdd (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
        (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) (C * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt (Fintype.card (GridParameters Φ β r))) ∧
      Le (fun a d => liftAdd a (-d)) (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
        (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) (C * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt (Fintype.card (GridParameters Φ β r)))

section Aux

variable {w : ZeroEstimates.Setup2}

private theorem le_mono_of_pointwise_eq {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : StructuralData w Γ}
    {y y' : StructuralData w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X hX2 => ?_⟩
  rw [← hy X]
  exact (h2 A X hX2).trans hδ

private theorem le_zero_of_is_empty {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    {act : WeightedStepFiberCompatibility.Box Q → WeightedStepFiberCompatibility.Box q → WeightedStepFiberCompatibility.Box Q} {ξ : StructuralData w (WeightedStepFiberCompatibility.Box Q)} {y : StructuralData w (WeightedStepFiberCompatibility.Box q)} :
    Le act ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => act (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

private theorem witt_filtered_mono_of_pointwise_eq {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {R R' o o' : ℝ} (h : HasUniformBoundedApproximation y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : HasUniformBoundedApproximation y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem witt_polynomial_inputs_top_path {Γ : Type} [Fintype Γ] : HasUniformPathApproximation (TransferCertificate.topPath : StructuralData w Γ) 0 0 0 :=
  fun _ _ => ⟨0, IsRat.topPath w.additionLawsExistIff, by simp [TransferCertificate.topPath]⟩


private theorem le_coord_shift_comp_injective {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ}
    {r : ℕ} {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂] (v : IntegralProjectivePoint) (hRhoSign : 0 < shiftedLevelCount β r)
    (Y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q))
    (g : WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q₂) → WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q₂))
    (hg : Function.Injective g) (hρ : (segmentDegree β r : ℝ) + 2 * r ≤ sc.T) (hQ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q)
    (hq : Real.log (∏ _α : GridParameters Φ β r, (q : ℝ)) + Real.log (∏ _α : GridParameters Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun a d => liftAdd a (g d)) (coordinateSetoid (β := β) v Q Y)
      (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) (PrimePowerApproximation.lowDigitSum sc 5) := by
  have hTFourthNonneg : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.hundred_le_T; positivity
  have hE := GradedFlag.shift_le_scaledFamily (w := w) (q := fun _ : GridParameters Φ β r => q) (q' := fun _ => Q) hScaled8 v
    (2 * r : ℝ≥0) (by push_cast; exact hρ) (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) Y) (fun γ => GradedFlag.lift (g γ))
    (fun γ α => by
      have hGValLeQTwo : ((g γ α).val : ℝ) ≤ Q₂ := by exact_mod_cast (ZMod.val_lt (g γ α)).le
      have habs : (|(GradedFlag.lift (g γ) α : ℤ)| : ℝ) = ((g γ α).val : ℝ) := by
        unfold GradedFlag.lift
        rw [Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs]
      exact le_trans (mul_le_mul_of_nonneg_right hGValLeQTwo hTFourthNonneg) hQ) hq hΓ hnm
  have hS := le_smul hE ((shiftedLevelCount β r : ℝ≥0)⁻¹)
  have he : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
  refine le_mono_of_pointwise_eq hS ?_ ?_ ?_
  · funext a d
    funext α
    simp [GradedFlag.addLift, GradedFlag.lift, liftAdd]
  · intro X
    have hinj : Function.Injective fun γ => GradedFlag.lift (g γ) := by
      intro a b hab
      apply hg
      funext α
      have h1 := congrFun hab α
      simp only [GradedFlag.lift, Nat.cast_inj] at h1
      exact ZMod.val_injective _ h1
    have hF : partitionValue w.A.toEquivariantModel (fun o => GradedFlag.lift (g (X o))) = partitionValue w.A.toEquivariantModel X :=
      partitionElement_eq_of_refines (fun ω ω' h => by show GradedFlag.lift (g (X ω)) = GradedFlag.lift (g (X ω')); rw [h]) (fun ω ω' h => hinj h)
    show ((shiftedLevelCount β r : ℝ≥0)⁻¹) • ((((segmentDegree β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0)) •
      partitionValue w.A.toEquivariantModel fun o => GradedFlag.lift (g (X o))) = (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X
    rw [smul_smul, hF]
    congr 1
    have hRhoNeZero : (shiftedLevelCount β r : ℝ≥0) ≠ 0 := by exact_mod_cast hRhoSign.ne'
    rw [show ((segmentDegree β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0) = (shiftedLevelCount β r : ℝ≥0) by simp [shiftedLevelCount]]
    exact inv_mul_cancel₀ hRhoNeZero
  · have hRhoInvLe2 : ((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ shiftedLevelCount β r := by exact_mod_cast hRhoSign
      push_cast
      exact inv_le_one_of_one_le₀ this
    calc (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 * PrimePowerApproximation.lowDigitSum sc 5 :=
          mul_le_mul_of_nonneg_right hRhoInvLe2 he
      _ = PrimePowerApproximation.lowDigitSum sc 5 := one_mul _

end Aux


set_option maxHeartbeats 800000 in
theorem wide_scale_local_shift_bound : WideScaleLocalShiftBound := by
  refine ⟨4000, 300, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q Q₂ _ _ _ R₀ hN hR hQLeAux hQ hQSpec hLogModulusLe hInputSide hInput hQTwoAux hLogQTwoLe
    hR₁ hR₂ J
  by_cases hSizeNonneg3 : Fintype.card (GridParameters Φ β r) = 0
  · have : IsEmpty (GridParameters Φ β r) := Fintype.card_eq_zero_iff.mp hSizeNonneg3
    rw [hSizeNonneg3, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · exact le_zero_of_is_empty (σ := GridParameters Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
    · exact le_zero_of_is_empty (σ := GridParameters Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
        (act := fun a d => liftAdd a (-d))
  have hM1 : (1 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hSizeNonneg3
  have hE := hR.env
  have hRhoSign : 0 < shiftedLevelCount β r := by
    have := hN.one_le_r
    unfold shiftedLevelCount
    omega
  set t : ℝ≥0 := Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) with htDef
  obtain ⟨hTNinthBound, hTSqLe, hTLeH, hGCube⟩ := lower_bounds_of_growth_hypotheses hE.prime_power_scale_of_bounds.1 hE.threshold_le_half hE.scaleCondition
  obtain ⟨hu0, hProdEq, huLeT, hUSqBound⟩ := scale_rpow_thousandth_bounds hE.prime_power_scale_of_bounds.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTNinthBound
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hTLeG := sc.threshold_le_half
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT.trans hTLeG
  have hGPos : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos hOneLeG
  have hTLeGSq : sc.T ≤ sc.G ^ 2 := hTLeG.trans (le_self_pow₀ hOneLeG (by norm_num))
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef
  have hMLeU : M ≤ u := hE.hMLePow
  have hMLeT : M ≤ sc.T := hMLeU.trans huLeT
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hLogModulusLeU : Real.log modulus7 ≤ u := hLogModulusLe.trans hR.hUSLe
  have hLogQTwoLeU : Real.log Q₂ ≤ u := hLogQTwoLe.trans hR.hUSLe
  have hQCastPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hQLeModulus : (Q : ℝ) ≤ modulus7 := by
    have hF : (1 : ℝ) ≤ 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 := by
      have h1 : (1 : ℝ) ≤ 4 ^ segmentDegree β r := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ segmentDegree β r + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (segmentDegree β r)]
      have h3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right hF hQCastPos.le
      _ ≤ modulus7 := hQLeAux
  have hLogQLeU : Real.log Q ≤ u := (Real.log_le_log hQCastPos hQLeModulus).trans hLogModulusLeU
  have hcard : Real.log (Fintype.card (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) = M * Real.log Q₂ := by
    rw [show Fintype.card (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂) = Q₂ ^ Fintype.card (GridParameters Φ β r) by
      simp [WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card, Finset.prod_const]]
    rw [Nat.cast_pow, Real.log_pow]
  have hMulLeUSq : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL hMNonneg).trans (mul_le_mul_of_nonneg_right hMLeU hu0)
  have hUSqLeTSq : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul huLeT huLeT hu0 hTPos.le
  have hLogConstProd : ∀ n : ℕ, Real.log (∏ _α : GridParameters Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.betaPos
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hrLeWeight : (r : ℝ) ≤ segmentDegree β r := by
    have h1 : 60 * (r : ℝ) / β ≤ segmentDegree β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.beta_le_one_twentieth hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have hTwentyLeTheta : (20 : ℝ) ≤ Θ := by
    have h1 := hR.hInvBetaLeTheta
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.beta_le_one_twentieth]
    linarith only [h1, h2]
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [hTwentyLeTheta]) (by norm_num)) hE.powerBound2
  have hRhoEq : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by simp [shiftedLevelCount]
  have hWeightAddTwoRLeT : (segmentDegree β r : ℝ) + 2 * r ≤ sc.T := by
    have hWeightLeTheta : (segmentDegree β r : ℝ) ≤ Θ := hR.hSizeLeTheta
    have h3 := mul_le_mul_of_nonneg_right hTwentyLeTheta (by linarith only [hTwentyLeTheta] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [hWeightLeTheta, h3, e, hThetaSqLeT, hrLeWeight, hTwentyLeTheta]
  have hRhoInvLe2 : (1 : ℝ) ≤ shiftedLevelCount β r := by rw [hRhoEq]; linarith only [hrLeWeight, hr1]
  have hRhoLeT2 : (shiftedLevelCount β r : ℝ) ≤ sc.T := by rw [hRhoEq]; exact hWeightAddTwoRLeT
  have hScaledRhoPos : 0 < scaledHeight2 h * shiftedLevelCount β r := by
    unfold scaledHeight2; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [htDef]; exact Real.toNNReal_pos.mpr hScaledRhoPos
  have htReal : (t : ℝ) = scaledHeight2 h * shiftedLevelCount β r := Real.coe_toNNReal _ hScaledRhoPos.le
  have hTLeScaledT : sc.T ≤ (t : ℝ) := by
    rw [htReal]
    refine hTLeH.trans ?_
    unfold scaledHeight2
    have := hN.h_pos
    nlinarith only [hRhoInvLe2, this]
  have hInvTLeDigitSum : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hGSqLeRDivT : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [htReal]; exact hScaledRhoPos), htReal]
    have e : sc.G ^ 2 * (scaledHeight2 h * shiftedLevelCount β r) = scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 := (one_div_le_one_div_of_le hTPos hTLeScaledT).trans hInvTLeDigitSum
  have hLogGLeG : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hGPos).trans (by linarith only)
  have hDivInvGSq : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have hLogRatioLeThreeG : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [hDivInvGSq]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hTLeG (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [hLogGLeG]
  have hLogRatioNonneg : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [hDivInvGSq]
    exact one_le_mul_of_one_le_of_one_le hOneLeT (one_le_pow₀ hOneLeG)
  have hQ₂ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q :=
    calc (Q₂ : ℝ) * sc.T ^ 4 = sc.T ^ 2 * (sc.T ^ 2 * Q₂) := by ring
      _ ≤ h * (sc.T ^ 2 * Q₂) := mul_le_mul_of_nonneg_right hTSqLe (by positivity)
      _ = h * sc.T ^ 2 * Q₂ := by ring
      _ ≤ Q := hQ
  have hq : Real.log (∏ _α : GridParameters Φ β r, (modulus7 : ℝ)) + Real.log (∏ _α : GridParameters Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [hLogConstProd, hLogConstProd, hProdEq]
    linarith only [hMulLeUSq hLogModulusLeU, hMulLeUSq hLogQLeU, hUSqBound]
  have hΓ : Real.log (Fintype.card (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [hcard, hProdEq]
    linarith only [hMulLeUSq hLogQTwoLeU, hUSqBound, mul_nonneg hu0 hu0]
  obtain ⟨hParamPos, hParamLe, hParamGe, hParamUpper, hParamSpec⟩ := scale_linear_combination_bounds (T := sc.T) (G := sc.G) (M := M) (ρ := (shiftedLevelCount β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) hTNinthBound hGCube hTLeG hMNonneg hMLeT hRhoInvLe2 hRhoLeT2 hLogRatioNonneg hLogRatioLeThreeG
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, hKBound, hKSpec⟩ := log_shift_parameter_bounds (T := sc.T) (G := sc.G) (M := M) (ρ := (shiftedLevelCount β r : ℝ))
    hTNinthBound hGCube hTLeG hMNonneg hMLeT hRhoInvLe2 hRhoLeT2 hK
  have hEntropyLeInvTSq : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.power_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by norm_num)))
  obtain ⟨hMain12, hScaleBound⟩ := scale_error_term_bounds (M := M) hTNinthBound hGCube hTLeG hMLeT sc.tPowInvPos.le hEntropyLeInvTSq
  have hr : TransferCertificate.ApproxRegime (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ hOneLeG (show 20 ≠ 0 by norm_num), hTNinthBound, hTLeG]
    · linarith only [le_self_pow₀ hOneLeG (show 2 ≠ 0 by norm_num), hTNinthBound, hTLeG]
    · exact pow_le_pow_right₀ hOneLeG (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeG (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ hOneLeG
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hE.lambdaLower2
  have hpi := stacked_vanishing_approx_bound (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ hOneLeG (show 3 ≠ 0 by norm_num), hTNinthBound, hTLeG])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hE.lambdaLower2) hK0 hParamLe hKBound le_rfl
  have hCoordinateShifted : ∀ i : Fin 3, HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
      (R₀ / t) (3 * PrimePowerApproximation.lowDigitSum sc 5) := by
    intro i
    have hH : Real.log (∏ _α : GridParameters Φ β r, (modulus7 : ℝ)) ≤ sc.T ^ 2 := by
      rw [hLogConstProd]; exact (hMulLeUSq hLogModulusLeU).trans hUSqLeTSq
    have hl := ZetaTheory.SieveParams.WideScaleCoordinateInputs.witt_poly_inputs_coordinate_map hr (some (threePoints i)) Q (Y := StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)
      (σ := sc.T) hN.one_le_r hOneLeT hTLeGSq hH (hRhoLeT2.trans hTLeGSq) hParamPos hParamGe hKSpec hpi
    exact witt_filtered_mono_of_pointwise_eq (ZetaTheory.WeightedStepFiberCompatibility.filtered_shifted_of_witt_inputs hl) (fun _ => rfl) (hParamUpper.trans hGSqLeRDivT)
      (by linarith only [hMain12, hInvTLeDigitSum])
  have hUnitFamilyShifted : HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) (R₀ / t) (3 * PrimePowerApproximation.lowDigitSum sc 5) := by
    have hH : ∀ X : SampleDomain → WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q₂), Uniform2 X →
        H (fun o => id (X o)) ≤ sc.T ^ 2 := by
      intro X hX
      have h1 : H X ≤ Real.log (Fintype.card (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) := AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.entropy_le_log_card2 hX.1
      rw [hcard] at h1
      exact h1.trans ((hMulLeUSq hLogQTwoLeU).trans hUSqLeTSq)
    have hz := TransferCertificate.pathApprox_reweight hr (1 : ℝ≥0) (by simp only [NNReal.coe_one]; exact one_le_pow₀ hOneLeG)
      (id : WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q₂) → _) hOneLeT hTLeGSq hH (by positivity) (by positivity)
      (witt_polynomial_inputs_top_path (w := w))
    refine witt_filtered_mono_of_pointwise_eq (ZetaTheory.WeightedStepFiberCompatibility.filtered_shifted_of_witt_inputs hz) (fun X => zero_box _) ?_ ?_
    · have := hParamSpec.trans hGSqLeRDivT
      simp only [NNReal.coe_one]
      linarith only [this]
    · simp only [NNReal.coe_one]
      linarith only [hScaleBound, hInvTLeDigitSum]
  have he : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTPos.le _
  have key : ∀ g : WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q₂) → WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q₂),
      Function.Injective g →
      Le (fun a d => liftAdd a (g d)) (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
        (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂))
        (300 * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
    intro g hg
    have hCoordinateLe : ∀ i : Fin 3, Le (fun a d => liftAdd a (g d))
        (coordinateSetoid (β := β) (some (threePoints i)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
        (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) (PrimePowerApproximation.lowDigitSum sc 5) := fun i =>
      le_coord_shift_comp_injective hE.prime_power_scale_of_bounds _ hRhoSign _ g hg hWeightAddTwoRLeT hQ₂ hq hΓ hE.hMLePow
    have hc := saturated_le_of_le threePoints_injective admissiblePoint_threePoints (by norm_num) ht (R := R₀) (R' := R₀)
      (ξ := fun i => coordinateSetoid (β := β) (some (threePoints i)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
      (y := fun _ => (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂))) hCoordinateLe hCoordinateShifted (fun _ => hUnitFamilyShifted)
    have hn := averaged_const_close threePoints_injective admissiblePoint_threePoints (by norm_num) ht
      (R := R₀) (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) hUnitFamilyShifted
    have hfin := le_of_close_right hc hn
    refine le_mono_error2 hfin ?_
    have hsq : 1 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hM1
    have hHundredDivTLe : (100 : ℝ) / t ≤ 100 * PrimePowerApproximation.lowDigitSum sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    have hTwentyTwoDivTLe : (22 : ℝ) / t ≤ 22 * PrimePowerApproximation.lowDigitSum sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    calc PrimePowerApproximation.lowDigitSum sc 5 + 20 * (3 * PrimePowerApproximation.lowDigitSum sc 5) + 100 / (t : ℝ) + 2 * (2 * (3 * PrimePowerApproximation.lowDigitSum sc 5) + 22 / (t : ℝ))
        ≤ 300 * PrimePowerApproximation.lowDigitSum sc 5 * 1 := by linarith
      _ ≤ 300 * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by gcongr
  exact ⟨key id Function.injective_id, key (fun d => -d) neg_injective⟩

end ZetaTheory.SieveParams.WideScaleStackReduction
