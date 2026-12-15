/- Reading edition
Shows nondegeneracy survives shifting by a function of an independent coordinate, compares
small powers of T, and combines estimates at three moduli to bound the total approximation
error.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.T.TruncatedTableComparison
public import P.Zeta.P.PushedComparisonTransfer
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.C.CarryBitsAndShearAdditivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.TransferCertificate ZetaTheory.SieveParams

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

theorem prob_exists_le_sum2 {ι : Type} [Fintype ι] (E : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold prob
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem nondegenerate_add_comp {Δ : Type} [Fintype Δ] {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {A : SampleDomain → ∀ α, ZMod (q α)} {V : SampleDomain → Δ} (h : Uniform2 fun o => (A o, V o))
    (g : Δ → ∀ α, ZMod (q α)) : Uniform2 fun o => A o + g (V o) := by
  let e : (∀ α, ZMod (q α)) × Δ ≃ (∀ α, ZMod (q α)) × Δ :=
    { toFun := fun p => (p.1 + g p.2, p.2)
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : Uniform2 fun o => (A o + g (V o), V o) := Uniform2.comp h (PrimeCoordinates.uniform_fibers_equiv e)
  exact ((nondegenerate_pair_iff (E := fun o => A o + g (V o)) (E' := V)).1 h2).1

theorem rpow_thousandth_product_le (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) :
    sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hScaled8.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (8 / 1000 : ℝ) := by
    have hPowLe : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) ≤ sc.T ^ (8 / 1000 : ℝ) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) (by norm_num)
    have : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) = 10 ^ (40 : ℝ) := by norm_num
    rw [this] at hPowLe
    have hTwoLe : (2 : ℝ) ≤ 10 ^ (40 : ℝ) := by
      have : (10 : ℝ) ^ (40 : ℝ) = 10 ^ (40 : ℕ) := by norm_cast
      rw [this]; norm_num
    linarith
  have e1 : sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) = 2 * sc.T ^ (2 / 1000 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hTPos]; norm_num
  have e2 : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (8 / 1000 : ℝ) * sc.T ^ (2 / 1000 : ℝ) := by
    rw [← Real.rpow_add hTPos]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hTPos.le _)

theorem three_level_error_assembly (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (hr : 1 ≤ r)
    (hRhoLe10 : (shiftedLevelCount β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hM : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : GridParameters Φ β r → ℕ → ℝ → ℝ≥0} {factorSize Q₃ Q₂ Q q₁ smallModulus : ℕ} [NeZero factorSize] [NeZero Q₃] [NeZero Q₂] [NeZero Q]
    [NeZero q₁] [NeZero smallModulus]
    (J₂ : ∀ x, w.VanishingWeights sc factorSize (a x)) (slicesQ : ∀ x, w.VanishingWeights sc Q₃ (a x))
    (ζ : ∀ x, CellStableFamily w sc q₁ (a x)) (hζ : ∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x))
    (h23 : (factorSize : ℝ) * sc.T ^ 10 ≤ Q₃) (hLogLeS2 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h12 : (q₁ : ℝ) * sc.T ^ 10 ≤ factorSize) (hLogCeilYBound : Real.log factorSize ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLogQTwoLe5 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQLower15 : 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁) (hQ₂ : (Q : ℝ) * sc.T ^ 4 ≤ Q₂)
    (hModLeQ : (smallModulus : ℝ) ≤ Q) (hCardMulLe8 : (Fintype.card (GridParameters Φ β r) : ℝ) * smallModulus ≤ Q) (v : Fin 3)
    (A : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)
    (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus) (hU : Uniform2 fun o => (A o, (B' o, Z o))) :
    dist ((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A ⊞₂
        ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B'))
      ((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y
          (fun o => liftAdd (A o) (liftAdd (B' o) (Z o))) ⊞₂
        ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B')) ≤
      2 * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) +
        8 * hKBound6 (sc.T ^ (-3 : ℝ)) ((Fintype.card (GridParameters Φ β r) : ℝ) * Real.log factorSize) +
        2 * PrimePowerApproximation.lowDigitSum sc 5 / (shiftedLevelCount β r : ℝ) +
        2 * hKBound6 ((Fintype.card (GridParameters Φ β r) : ℝ) * smallModulus / Q)
          ((Fintype.card (GridParameters Φ β r) : ℝ) * Real.log factorSize) := by
  classical
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef
  set ρ : ℝ≥0 := (shiftedLevelCount β r : ℝ≥0) with hRhoDef
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTGeOne : (1 : ℝ) ≤ sc.T := by linarith
  have hLeAll : ∀ x, Le (PrimePowerApproximation.addLiftedResidue factorSize q₁) (J₂ x).toRationalApproximantFamily.toStructuralData (ζ x).toStructuralData (PrimePowerApproximation.lowDigitSum sc 1) := fun x =>
    PrimePowerApproximation.le_regular_of_le (fun _ _ => le_rfl) (J₂ x) (J₂ x) h23 hLogLeS2 (slicesQ x) (hζ x) h12 hLogCeilYBound hScaled8
  have hpi := le_stack (act := fun _ => PrimePowerApproximation.addLiftedResidue factorSize q₁) hLeAll
  have he1 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg (by linarith) _
  have hLowDigitFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _x : GridParameters Φ β r, PrimePowerApproximation.lowDigitSum sc 1 ^ 2) = PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he1, mul_comm]
  rw [hsq] at hpi
  have hbase : Le liftAdd (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData) (StructuralData.stack fun x => (ζ x).toStructuralData)
      (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M) := hpi
  set S : ℝ := M * Real.log factorSize with hSEq3
  have hS : ∑ _x : GridParameters Φ β r, Real.log (factorSize : ℝ) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hRho := asympMonotone_smul3 ρ (PrimePowerApproximation.asympMonotone_stack hScaled8 hM (fun _ => hLogCeilYBound) J₂ hS)
  have hSmulLe := le_smul hbase ρ
  have hLogProdLe : Real.log (∏ _x : GridParameters Φ β r, (factorSize : ℝ)) ≤ S := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
  have hCoeffAbs : ∀ u : ℤ, some (threePoints v) = some u → |u| ≤ 2 := by
    intro u hu
    rw [Option.some_inj] at hu
    subst hu
    fin_cases v <;> simp [threePoints]
  have hBaseAddTwoRLeT : (segmentDegree β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have h1 : (segmentDegree β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) = shiftedLevelCount β r := by
      push_cast [shiftedLevelCount]; ring
    rw [h1]
    exact hRhoLe10.trans (Real.rpow_le_self_of_one_le hTGeOne (by norm_num))
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hTGeOne
  have hPowFourLeTen : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hTGeOne (by norm_num)
  have hNonneg : (0 : ℝ) ≤ smallModulus := Nat.cast_nonneg _
  have hScaledLeQ2 : ∀ _α : GridParameters Φ β r, (smallModulus : ℝ) * sc.T ^ 4 ≤ Q₂ := fun _ =>
    (mul_le_mul_of_nonneg_right hModLeQ (by positivity)).trans hQ₂
  have hq'' : ∀ _α _β : GridParameters Φ β r, 3 ^ segmentDegree β r * (segmentDegree β r + 1) * (smallModulus : ℝ) * sc.T ^ 4 ≤ q₁ := by
    intro _ _
    refine le_trans ?_ hQLower15
    have hThreePowLeFourPow : (3 : ℝ) ^ segmentDegree β r ≤ 4 ^ segmentDegree β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ segmentDegree β r + 1 := by positivity
    calc 3 ^ segmentDegree β r * (segmentDegree β r + 1) * (smallModulus : ℝ) * sc.T ^ 4
        = 3 ^ segmentDegree β r * (segmentDegree β r + 1) * (sc.T ^ 4 * smallModulus) := by ring
      _ ≤ 4 ^ segmentDegree β r * (segmentDegree β r + 1) * (sc.T ^ 10 * smallModulus) := by
          gcongr
      _ = 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus := by ring
  have hMNonneg : 0 ≤ M := Nat.cast_nonneg _
  have hLogProdSum : Real.log (∏ _α : GridParameters Φ β r, (Q₂ : ℝ)) + Real.log (∏ _α : GridParameters Φ β r, (factorSize : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ]
    have hl : Real.log Q₂ + Real.log factorSize ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (GridParameters Φ β r) : ℕ) : ℝ) * Real.log Q₂ + ((Fintype.card (GridParameters Φ β r) : ℕ) : ℝ) * Real.log factorSize
        = M * (Real.log Q₂ + Real.log factorSize) := by rw [hMDef]; ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) := by
          have hLogSumNonneg : 0 ≤ Real.log Q₂ + Real.log factorSize := by
            have a1 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have a2 : (1 : ℝ) ≤ factorSize := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have := Real.log_nonneg a1; have := Real.log_nonneg a2; linarith
          exact mul_le_mul hM hl hLogSumNonneg hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := rpow_thousandth_product_le hScaled8
  have hFlagSpec := GradedFlag.pushed_le_of_le (Q' := fun _ => Q₂) (q' := fun _ => smallModulus) hScaled8 (some (threePoints v)) hCoeffAbs
    (2 * r : ℝ≥0) hBaseAddTwoRLeT _ _ hSmulLe hRho hLogProdLe hScaledLeQ2 hq'' hLogProdSum hM
  have hRhoInv := le_smul hFlagSpec (ρ⁻¹)
  have hQLeQ2 : (Q : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hT4Ge) hQ₂
  have hLogQLeRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)) hQLeQ2).trans hLogQTwoLe5
  have hBoxCoord : ∀ (γ : WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (α : GridParameters Φ β r),
      (|GradedFlag.lift γ α| : ℝ) * sc.T ^ 4 ≤ ((fun _ => Q₂) α : ℕ) := by
    intro γ α
    have hLiftAbs : (|GradedFlag.lift γ α| : ℝ) ≤ Q := by
      simp only [GradedFlag.lift, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (γ α)).le
    exact (mul_le_mul_of_nonneg_right hLiftAbs (by positivity)).trans hQ₂
  have hLogProdSumLe : Real.log (∏ _α : GridParameters Φ β r, (factorSize : ℝ)) + Real.log (∏ _α : GridParameters Φ β r, (Q₂ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by linarith [hLogProdSum]
  have hΓ : Real.log (Fintype.card (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hc : Fintype.card (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) = Q ^ Fintype.card (GridParameters Φ β r) := by
      simp [WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card]
    rw [hc]
    push_cast
    rw [Real.log_pow]
    have h0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (GridParameters Φ β r) : ℕ) : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul hM (by linarith) h0 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := rpow_thousandth_product_le hScaled8
  have hGradedFlag := GradedFlag.shift_le_scaledFamily (q' := fun _ => Q₂) hScaled8 (some (threePoints v)) (2 * r : ℝ≥0) hBaseAddTwoRLeT
    (StructuralData.smul ρ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)) (fun γ => GradedFlag.lift γ) hBoxCoord hLogProdSumLe hΓ hM
  have hRhoInv2 := le_smul hGradedFlag (ρ⁻¹)
  set x₂ := coordinateSetoid (β := β) (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData) with hx₂
  set xOriginal := coordinateSetoid (β := β) (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData) with hxo
  set pa : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) :=
    StructuralData.smul ρ⁻¹ (GradedFlag.scaledPartitionFamily2 ((segmentDegree β r : ℝ≥0) + (2 * r : ℝ≥0)) fun γ => GradedFlag.lift γ) with hpa
  have hLocalJetLe : Le liftAdd x₂ xOriginal _ := hRhoInv
  have hLiftLe : Le (fun Z γ => GradedFlag.addLift Z (GradedFlag.lift γ)) x₂ pa _ := hRhoInv2
  have hc1 := le_add_right2
    (le_comap_right hLocalJetLe (snd_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)))
    (comap2 Prod.fst (fst_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus)) pa)
  have hFstComapAdd : ControlledApprox (add (comap2 Prod.fst (fst_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus)) pa)
      (comap2 Prod.snd (snd_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)) xOriginal))
      (add (comap2 Prod.snd (snd_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)) xOriginal)
      (comap2 Prod.fst (fst_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus)) pa)) 0 := by
    intro X _
    show dist (_ ⊞₂ _) (_ ⊞₂ _) ≤ 0
    rw [box_comm, dist_self]
  have hLiftComparison := le_of_close_right (le_add_right2
    (le_comap_right hLiftLe (fst_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus)))
    (comap2 Prod.snd (snd_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)) xOriginal)) hFstComapAdd
  have hcomp := le_comp hc1 hLiftComparison
  have hPairComparison := hcomp.2 A (fun o => (B' o, Z o)) hU
  have hlift : partitionValue w.A.toEquivariantModel (fun o => GradedFlag.lift (B' o)) = partitionValue w.A.toEquivariantModel B' := by
    refine partitionElement_eq_of_refines (fun ω ω' h => by simp only [h]) (fun ω ω' h => ?_)
    funext α
    have h1 := congrFun h α
    simp only [GradedFlag.lift, Nat.cast_inj] at h1
    exact ZMod.val_injective _ h1
  have hRhoNeZero : (ρ : ℝ≥0) ≠ 0 := by
    rw [hRhoDef]; unfold shiftedLevelCount; positivity
  have hSndComapAdd : (add (comap2 Prod.snd (snd_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)) xOriginal)
      (comap2 Prod.fst (fst_isBalanced (Φ := WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus)) pa)).Y
        (fun o => (B' o, Z o)) = xOriginal.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B' := by
    show xOriginal.Y (fun o => Z o) ⊞₂ pa.Y (fun o => B' o) = _
    congr 1
    show ρ⁻¹ • (((segmentDegree β r : ℝ≥0) + (2 * r : ℝ≥0)) • partitionValue w.A.toEquivariantModel fun o => GradedFlag.lift (B' o)) = _
    have hsum : (segmentDegree β r : ℝ≥0) + (2 * r : ℝ≥0) = ρ := by rw [hRhoDef]; push_cast [shiftedLevelCount]; ring
    rw [hsum, smul_smul, inv_mul_cancel₀ hRhoNeZero, one_smul, hlift]
  rw [hSndComapAdd] at hPairComparison
  set V : SampleDomain → (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) × (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus) :=
    fun o => (B' o, Z o) with hV
  set X₁ : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂ :=
    fun o => GradedFlag.addLift (liftAdd (A o) (Z o)) (GradedFlag.lift (B' o)) with hX₁
  set X₂ : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂ := fun o => liftAdd (A o) (liftAdd (B' o) (Z o)) with hX₂
  have hXOneNondegenerate : Uniform2 X₁ := by
    have := nondegenerate_add_comp (A := A) (V := V) hU
      (fun d α => (((d.2 α).val : ℕ) : ZMod Q₂) + (((d.1 α).val : ℤ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    simp only [X₁, V, GradedFlag.addLift, liftAdd, GradedFlag.lift, Pi.add_apply]
    ring
  have hXTwoNondegenerate : Uniform2 X₂ := by
    have := nondegenerate_add_comp (A := A) (V := V) hU (fun d α => (((liftAdd d.1 d.2 α).val : ℕ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    rfl
  have hVNondegenerate : Uniform2 V := ((nondegenerate_pair_iff (E := A) (E' := V)).1 hU).2.1
  have hPairNondegenerate : ∀ α : GridParameters Φ β r, Uniform2 fun o => (B' o α, Z o α) := by
    let e : (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) × (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus) ≃
        (∀ _ : GridParameters Φ β r, ZMod Q × ZMod smallModulus) :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun p => rfl
        right_inv := fun f => rfl }
    have h1 : Uniform2 fun o α => (B' o α, Z o α) := Uniform2.comp hVNondegenerate (PrimeCoordinates.uniform_fibers_equiv e)
    exact ((nondegenerate_family_iff (E := fun α o => (B' o α, Z o α))).1 h1).1
  have hsub : ∀ o, X₁ o ≠ X₂ o → ∃ α, Q ≤ (B' o α).val + (Z o α).val := by
    intro o ho
    by_contra hn
    simp only [not_exists, not_le] at hn
    apply ho
    funext α
    have hz : (Z o α).val < Q := lt_of_lt_of_le (ZMod.val_lt _) (by exact_mod_cast hModLeQ)
    have hZCastVal : (((Z o α).val : ZMod Q)).val = (Z o α).val := ZMod.val_natCast_of_lt hz
    have hAddVal : (B' o α + ((Z o α).val : ZMod Q)).val = (B' o α).val + (Z o α).val := by
      rw [ZMod.val_add_of_lt (by rw [hZCastVal]; exact hn α), hZCastVal]
    simp only [X₁, X₂, GradedFlag.addLift, liftAdd, GradedFlag.lift, hAddVal]
    push_cast
    ring
  have hMismatchLe : prob (fun o => X₁ o ≠ X₂ o) ≤ M * smallModulus / Q := by
    calc prob (fun o => X₁ o ≠ X₂ o) ≤ prob (fun o => ∃ α, Q ≤ (B' o α).val + (Z o α).val) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ α, prob (fun o => Q ≤ (B' o α).val + (Z o α).val) := prob_exists_le_sum2 _
      _ ≤ ∑ _α : GridParameters Φ β r, (smallModulus : ℝ) / Q :=
          Finset.sum_le_sum fun α _ => WeightedStepFiberCompatibility.PairDecomposition.carry_measure_le_div _ _ (hPairNondegenerate α)
      _ = M * smallModulus / Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hFlag := asympMonotone_smul3 ρ⁻¹ (GradedFlag.asympMonotone_pushed (q' := fun _ => Q₂) (some (threePoints v)) (2 * r : ℝ≥0)
    (StructuralData.smul ρ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)) hLogProdLe)
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hTauNonneg : 0 ≤ M * smallModulus / Q := by positivity
  have hτ1 : M * smallModulus / Q ≤ 1 := (div_le_one hQPos).2 hCardMulLe8
  have hm := hFlag X₁ X₂ hXOneNondegenerate hXTwoNondegenerate _ hTauNonneg hτ1 hMismatchLe
  have hRhoCast : ((ρ : ℝ≥0) : ℝ) = (shiftedLevelCount β r : ℝ) := by rw [hRhoDef]; rfl
  have hRhoRealPos : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by
    have : (0 : ℝ) < ((ρ : ℝ≥0) : ℝ) := by positivity
    rwa [hRhoCast] at this
  have hinv : ((ρ⁻¹ : ℝ≥0) : ℝ) = (shiftedLevelCount β r : ℝ)⁻¹ := by rw [NNReal.coe_inv, hRhoCast]
  have hsum : ((segmentDegree β r : ℝ) + ((2 * (r : ℝ≥0) : ℝ≥0) : ℝ)) = (shiftedLevelCount β r : ℝ) := by
    push_cast [shiftedLevelCount]; ring
  rw [← hMDef] at hPairComparison
  have hm' : dist (x₂.Y X₁) (x₂.Y X₂) ≤ 2 * hKBound6 (M * smallModulus / Q) S := by
    refine hm.trans (le_of_eq ?_)
    rw [hinv, hsum]
    field_simp
    ring
  have hAddDistLe : dist (x₂.Y A ⊞₂ (xOriginal.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B'))
      (x₂.Y X₁ ⊞₂ (xOriginal.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B')) ≤
      2 * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M + 8 * hKBound6 (sc.T ^ (-3 : ℝ)) S + 2 * PrimePowerApproximation.lowDigitSum sc 5 / (shiftedLevelCount β r : ℝ) := by
    refine hPairComparison.trans (le_of_eq ?_)
    rw [hinv, hRhoCast]
    field_simp
    ring
  have hDistComparison := dist_box_eq_of_compatible (x₂.Y X₁) (xOriginal.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') (x₂.Y X₂)
    (xOriginal.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B')
  rw [dist_self, add_zero] at hDistComparison
  have hDistTriangle := dist_triangle (x₂.Y A ⊞₂ (xOriginal.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B'))
    (x₂.Y X₁ ⊞₂ (xOriginal.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B')) (x₂.Y X₂ ⊞₂ (xOriginal.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B'))
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
