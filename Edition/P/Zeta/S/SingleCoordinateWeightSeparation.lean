/- Reading edition
Combines cancellation of partition weights with numerical error estimates to bound the
distance between a transformed modular family and a box sum of two graded families.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.W.WeightSplittingAssembly
public import P.Zeta.L.LowerPartCutOutBound
public import P.Zeta.R.ResidualCutOutComparison
public import P.Zeta.T.ThresholdResidualDistance
public import P.Zeta.L.LowerUpperSplitComparison
public import P.Zeta.B.BoxCombinationEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem is_balanced_map_add_snd_val (n m : ℕ) [NeZero n] [NeZero m] :
    isBalancedMap fun v : ZMod n × ZMod m => v.1 + ((v.2.val : ℕ) : ZMod n) := by
  intro c
  have e : {v : ZMod n × ZMod m // v.1 + ((v.2.val : ℕ) : ZMod n) = c} ≃ ZMod m :=
    { toFun := fun v => v.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, rfl⟩
        apply Subtype.ext
        simp
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem cut_weight_partition_pair_cancel {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (θ : ℝ≥0) (ξ : StructuralData w Γ) (y : StructuralData w Δ)
    {V : SampleDomain → Γ × Δ} (hV : Uniform2 V) :
    cut2 w.A.toEquivariantModel θ (ξ.Y (fun o => (V o).1) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2) ⊞₂
            y.Y (fun o => (V o).2) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) =
      ξ.Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) := by
  set A : SampleDomain → Γ := fun o => (V o).1
  set X : SampleDomain → Δ := fun o => (V o).2
  have h : Uniform2 (pair2 A X) := hV
  obtain ⟨hA, hX, hi⟩ := nondegenerate_pair_iff.1 h
  have hThreeFamilySpec : ∀ (ξ₁ : StructuralData w Γ) (y₁ p₁ : StructuralData w Δ),
      ξ₁.Y A ⊞₂ (y₁.Y X ⊞₂ p₁.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ p₁.Y X := fun ξ₁ y₁ p₁ =>
    (dist_box_and_assoc_of_indep (W := w.A.toEquivariantModel) hi (polar_of_firstMoment_eq_zero (ξ₁.mean A hA)) (ξ₁.fix A hA) (y₁.fix X hX)
      (p₁.fix X hX)).2
  have hFourFamilySpec : ∀ (ξ₁ ξ₂ : StructuralData w Γ) (y₁ y₂ : StructuralData w Δ),
      (ξ₁.Y A ⊞₂ ξ₂.Y A) ⊞₂ (y₁.Y X ⊞₂ y₂.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ (ξ₂.Y A ⊞₂ y₂.Y X) := by
    intro ξ₁ ξ₂ y₁ y₂
    have hm : (ξ₁.Y A ⊞₂ ξ₂.Y A).mean2 = 0 := by rw [Filtration2.degree_box, ξ₁.mean A hA, ξ₂.mean A hA, add_zero]
    exact ((indep_product_formulas (W := w.A.toEquivariantModel) hi (polar_of_firstMoment_eq_zero (ξ₁.mean A hA)) (polar_of_firstMoment_eq_zero (ξ₂.mean A hA))
      (polar_of_firstMoment_eq_zero hm) (ξ₁.fix A hA) (ξ₂.fix A hA) (y₁.fix X hX) (y₂.fix X hX)).2.2).symm
  have hs := regularize_Y_eq_of_split θ (φ := Prod.fst) (ψ := Prod.snd) (fun a b hab => by simpa using hab)
    (StructuralData.box ξ y) V hV hi (ξ.fix A hA) (y.fix X hX) (ξ.mean A hA) (y.mean X hX) rfl
  have hz : ∀ (Γ' : Type) [Fintype Γ'] (U : SampleDomain → Γ'), (topPath : StructuralData w Γ').Y U = 0 := fun _ _ _ => rfl
  have e1 : ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel X ⊞₂ y.Y X ⊞₂ θ • partitionValue w.A.toEquivariantModel A =
      (ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel A) ⊞₂ (θ • partitionValue w.A.toEquivariantModel X ⊞₂ y.Y X) := by
    have a1 := hThreeFamilySpec ξ (StructuralData.scaledPartitionFamily θ) y
    have a2 := hFourFamilySpec ξ (StructuralData.scaledPartitionFamily θ) (add (StructuralData.scaledPartitionFamily θ) y) topPath
    simp only [hz, MetricCone.box_zero] at a2
    change ξ.Y A ⊞₂ (θ • partitionValue w.A.toEquivariantModel X ⊞₂ y.Y X) = (ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel X) ⊞₂ y.Y X at a1
    change (ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel A) ⊞₂ (θ • partitionValue w.A.toEquivariantModel X ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ (θ • partitionValue w.A.toEquivariantModel X ⊞₂ y.Y X)) ⊞₂ θ • partitionValue w.A.toEquivariantModel A at a2
    rw [← a1, a2]
  have e2 : (ξ.Y A ⊞₂ y.Y X ⊞₂ θ • partitionValue w.A.toEquivariantModel A) ⊞₂ θ • partitionValue w.A.toEquivariantModel X =
      (ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel A) ⊞₂ (θ • partitionValue w.A.toEquivariantModel X ⊞₂ y.Y X) := by
    have hLocalFamilyEstimate := hFourFamilySpec ξ (StructuralData.scaledPartitionFamily θ) y topPath
    simp only [hz, MetricCone.box_zero] at hLocalFamilyEstimate
    change (ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel A) ⊞₂ y.Y X = (ξ.Y A ⊞₂ y.Y X) ⊞₂ θ • partitionValue w.A.toEquivariantModel A at hLocalFamilyEstimate
    have hAddLocalEstimate := hThreeFamilySpec (add ξ (StructuralData.scaledPartitionFamily θ)) y (StructuralData.scaledPartitionFamily θ)
    change (ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel A) ⊞₂ (y.Y X ⊞₂ θ • partitionValue w.A.toEquivariantModel X) =
      ((ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel A) ⊞₂ y.Y X) ⊞₂ θ • partitionValue w.A.toEquivariantModel X at hAddLocalEstimate
    rw [← hLocalFamilyEstimate, ← hAddLocalEstimate, MetricCone.box_comm (y.Y X)]
  change cut2 w.A.toEquivariantModel θ (ξ.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel X ⊞₂ y.Y X ⊞₂ θ • partitionValue w.A.toEquivariantModel A) = _
  rw [e1, ← e2]
  exact hs

theorem low_digit_error_two_le_three (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    2 * lowDigitSum sc 2 + √(sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 +
      4 * lowDigitSum sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2) + 4 * lowDigitSum sc 2 ^ 2) ≤
      lowDigitSum sc 3 := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have e2 : lowDigitSum sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold lowDigitSum; norm_num
  have hScaleAtThree : lowDigitSum sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold lowDigitSum; norm_num
  set r : ℝ := sc.T ^ (-(91 / 1800 : ℝ)) with hr
  set k : ℝ := sc.T ^ (1 / 100 : ℝ) with hk
  set ε : ℝ := lowDigitSum sc 2 with hε
  have hr0 : 0 ≤ r := by positivity
  have hCardNe2 : 0 ≤ k := by positivity
  have hε0 : 0 ≤ ε := by rw [e2]; positivity
  have hKEpsEqRSq : k * ε = r ^ 2 := by
    rw [e2, hk, hr, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le, ← Real.rpow_add hTPos4]
    norm_num
  have hEpsLeR : ε ≤ r := by
    rw [e2, hr]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hsq : √(k ^ 2 + k * ε) ≤ k + r := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [hKEpsEqRSq]
    nlinarith
  have hRadicandLeFourRSq : k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2 ≤ (4 * r) ^ 2 := by
    have h1 : 4 * ε * √(k ^ 2 + k * ε) ≤ 4 * ε * (k + r) := by gcongr
    have h2 : ε * r ≤ r * r := by gcongr
    nlinarith
  have hSqrtLeFourR : √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hRadicandLeFourRSq
  have hSixLeTPow : (6 : ℝ) ≤ sc.T ^ (657 / 48600 : ℝ) := by
    have a1 : (6 : ℝ) ^ (100 : ℕ) ≤ sc.T := by
      refine le_trans ?_ hT
      calc (6 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (100 : ℕ) := by gcongr; norm_num
        _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have a2 : (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    calc (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ := a2
      _ ≤ sc.T ^ ((100 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) a1 (by positivity)
      _ ≤ sc.T ^ (657 / 48600 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have h3 : 6 * r ≤ lowDigitSum sc 3 := by
    have : lowDigitSum sc 3 = r * sc.T ^ (657 / 48600 : ℝ) := by
      rw [hScaleAtThree, hr, ← Real.rpow_add hTPos4]; norm_num
    rw [this]
    nlinarith
  calc 2 * ε + √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 2 * r + 4 * r := by gcongr
    _ = 6 * r := by ring
    _ ≤ lowDigitSum sc 3 := h3

theorem single_coordinate_split_error {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂] {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : sc.T⁻¹ ≤ θ) (hThetaLeOne : θ ≤ 1) (hT : isAdmissible2 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (ballData : w.VanishingWeights sc Q a) (stepFamily2 : w.VanishingWeights sc Q (fun m μ => min (a m μ) θ)) (hSubVanish3 : w.VanishingWeights sc Q (fun m μ => a m μ - θ))
    (hHalfVanish2 : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • a)) (hHalfSumMinVanish : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (hHalfSumSubVanish : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (hMinVanishQ : w.VanishingWeights sc Q₂ (fun m μ => min (a m μ) θ))
    {ζ : CellStableFamily w sc q a} {hLower7 : CellStableFamily w sc q (fun m μ => min (a m μ) θ)}
    {upperFamily : CellStableFamily w sc q' (fun m μ => a m μ - θ)} {residualFamily : CellStableFamily w sc q (fun m μ => a m μ - θ)}
    {hFamilyLeft : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • a)} {hFamilyRight : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {hFamilyAux3 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))}
    (hζ : CellApproximationBounds ζ) (hLowerApprox2 : CellApproximationBounds hLower7) (hRangeAux3 : CellApproximationBounds upperFamily) (hResidualFamily : CellApproximationBounds residualFamily) (hFamilyBound4 : CellApproximationBounds hFamilyLeft) (hFamilyBoundAux : CellApproximationBounds hFamilyRight)
    (hFamilyProps : CellApproximationBounds hFamilyAux3) {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (cut2 w.A.toEquivariantModel θ (cut2 w.A.toEquivariantModel 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • partitionValue w.A.toEquivariantModel X' ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') ⊞₂
        θ • partitionValue w.A.toEquivariantModel Z))
      (hLower7.Y Z ⊞₂ upperFamily.Y X') ≤ lowDigitSum sc 3 := by
  have hm := is_balanced_map_add_snd_val q q'
  let y₀ : StructuralData w (ZMod q × ZMod q') :=
    reweight θ Prod.snd (comap2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm ζ.toStructuralData)
  let y₁ : StructuralData w (ZMod q × ZMod q') :=
    reweight θ Prod.snd (comap2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm hLower7.toStructuralData)
  let y₂ : StructuralData w (ZMod q × ZMod q') :=
    comap2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm residualFamily.toStructuralData
  let liftedFamily : StructuralData w (ZMod q × ZMod q') := reweight θ Prod.snd (comap2 Prod.fst fst_isBalanced hLower7.toStructuralData)
  let y₂' : StructuralData w (ZMod q × ZMod q') := comap2 Prod.snd snd_isBalanced upperFamily.toStructuralData
  have hA : ControlledApprox y₀ (add y₁ y₂) (2 * lowDigitSum sc 2) := fun V hV =>
    ProductInterpolation.full_split_dist_le_two_lowDigitSum hT hQ hLogQBound4 hq ballData stepFamily2 hSubVanish3 hHalfVanish2 hHalfSumMinVanish hHalfSumSubVanish hζ hLowerApprox2 hResidualFamily hFamilyBound4 hFamilyBoundAux hFamilyProps
      (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₁ : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd y₁) liftedFamily (lowDigitSum sc 2) := fun V hV =>
    ProductInterpolation.lower_cutOut_dist_le_lowDigitSum hThetaLeOne hT hQ hLogQBound4 hq stepFamily2 hQ₂ hLogQTwoLe hMinVanishQ hLowerApprox2 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₂ : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd y₂) y₂' (lowDigitSum sc 2) := fun V hV =>
    ProductInterpolation.residual_cutOut_dist_upper_le hT hQ hLogQBound4 hq hSubVanish3 hResidualFamily hRangeAux3 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have hTPos4 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hε : 0 ≤ lowDigitSum sc 2 := Real.rpow_nonneg hTPos4 _
  have hCardNe2 : 0 ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_nonneg hTPos4 _
  set E : ℝ := 2 * lowDigitSum sc 2 + √(sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 +
      4 * lowDigitSum sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2) + 4 * lowDigitSum sc 2 ^ 2) with hE
  have hC : ControlledApprox (doubleReweightAndCut 2 Prod.fst Prod.snd y₀) (add liftedFamily y₂') E := by
    intro V hV
    have hd : dist (y₁.Y V) (y₂.Y V) ^ 2 ≤ dist (liftedFamily.Y V) (y₂'.Y V) ^ 2 + sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 :=
      ProductInterpolation.dist_sq_residual_threshold_le hθ hThetaLeOne hT hQ hLogQBound4 hq ballData stepFamily2 hSubVanish3 hHalfVanish2 hQ₂ hLogQTwoLe hMinVanishQ hLowerApprox2 hResidualFamily hRangeAux3 hFamilyBound4
        (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hmid := DigitLift.dist_sq_add_cut_le hε (mul_nonneg hCardNe2 hε) h₁ h₂ hV hd
    have hdl : dist (liftedFamily.Y V) (y₂'.Y V) ≤ sc.T ^ (1 / 100 : ℝ) :=
      ProductInterpolation.lower_shift_dist_upper_le hThetaLeOne hT hQ hLogQBound4 hq stepFamily2 hSubVanish3 hLowerApprox2 hRangeAux3 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hDistSqLe : dist (liftedFamily.Y V) (y₂'.Y V) ^ 2 ≤ (sc.T ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
    have hB := ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd hA V hV
    have hsq : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add liftedFamily y₂').Y V) ^ 2 ≤
        sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 +
          4 * lowDigitSum sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2) + 4 * lowDigitSum sc 2 ^ 2 := by
      refine hmid.trans ?_
      gcongr
    calc dist ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V) ((add liftedFamily y₂').Y V)
        ≤ dist ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V) ((doubleReweightAndCut 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) +
          dist ((doubleReweightAndCut 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add liftedFamily y₂').Y V) := dist_triangle _ _ _
      _ ≤ E := add_le_add hB ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
  have hF := ControlledApprox.cutOutInWeight θ (ControlledApprox.reweight θ Prod.fst hC) (fun o => (Z o, X' o)) hIndep
  have key : dist (cut2 w.A.toEquivariantModel θ (cut2 w.A.toEquivariantModel 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • partitionValue w.A.toEquivariantModel X' ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') ⊞₂
        θ • partitionValue w.A.toEquivariantModel Z))
      ((cutOutInWeight θ (reweight θ Prod.fst (add liftedFamily y₂'))).Y (fun o => (Z o, X' o))) ≤ E := hF
  have hreg : (cutOutInWeight θ (reweight θ Prod.fst (add liftedFamily y₂'))).Y (fun o => (Z o, X' o)) = hLower7.Y Z ⊞₂ upperFamily.Y X' :=
    cut_weight_partition_pair_cancel θ hLower7.toStructuralData upperFamily.toStructuralData hIndep
  rw [hreg] at key
  exact key.trans (low_digit_error_two_le_three hT.1)

end ZetaTheory.GradedFamilyTransfer
