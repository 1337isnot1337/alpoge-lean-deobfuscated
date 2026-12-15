/- Reading edition
Under a shift-comparison hypothesis with error δ and bounded energies, the Gram pairing
with an approximant is at least the cross energy minus small errors. Proved for one factor
and for stacked products.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.I.IndependentSumGram
public import P.ZeroEstimates.I.IndependentBoxSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a g : ℕ → ℝ → ℝ≥0}


theorem gram_lower_bound_of_le (hT : isAdmissible2 sc) {scaledRoot : ℝ} (hOneLeLevel : 1 ≤ scaledRoot) (hNormLe19 : scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ))
    (hga : crossEnergy sc.n a a ≤ scaledRoot ^ 2) (hgg : crossEnergy sc.n g g ≤ scaledRoot ^ 2) {Δ : Type} [Fintype Δ]
    {q' Q : ℕ} [NeZero q'] [NeZero Q] (χ : Δ → ZMod q') (hχ : isBalancedMap χ) (ballData : w.VanishingWeights sc Q a)
    (y : StructuralData w Δ)
    (hy : ∀ X : SampleDomain → Δ, Uniform2 X → norm2 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ} (h : Le (fun (b : ZMod Q) (d : Δ) => b + ((χ d).val : ZMod Q)) ballData.toRationalApproximantFamily.toStructuralData y δ)
    (hQ : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (yPrime2 : w.VanishingWeights sc Q g)
    {ζ : CellStableFamily w sc q' g} (hζ : CellApproximationBounds ζ) {X : SampleDomain → Δ} (hX : Uniform2 X) :
    crossEnergy sc.n a g - lowDigitSum sc 1 - 10 * δ * scaledRoot ≤ pairing2 (y.Y X) (ζ.Y fun o => χ (X o)) := by
  classical
  obtain ⟨hTHuge, -, hETLeOne⟩ := hT
  obtain ⟨hLiftSmulL, hSmallErrorBound⟩ := IndependentSums.small sc.T sc.e hTHuge hETLeOne
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTHuge
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  clear hTHuge
  have hSmallPowLeHalf : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := IndependentSums.rpow_one_div_thousand_le_half hHundredLeT
  have hLogQLe : Real.log Q ≤ sc.T / 2 := hLogQBound4.trans hSmallPowLeHalf
  set X' : SampleDomain → ZMod q' := fun o => χ (X o) with hX'
  have hDeterminedBy : determinedBy X' X := fun ω ω' hω => by simp only [hX', hω]
  have hXPrimeNondeg : Uniform2 X' := Uniform2.comp hX hχ
  obtain ⟨B, hBNondeg2, hBX⟩ := PrimeCoordinates.exists_nondegenerate_indep (ZMod Q) hX.1
  have hBXNondeg : Uniform2 (pair2 B X) := nondegenerate_pair_iff.2 ⟨hBNondeg2, hX, hBX⟩
  have hBXPrimeNondeg : Uniform2 (pair2 B X') :=
    nondegenerate_pair_iff.2 ⟨hBNondeg2, hXPrimeNondeg, hBX.mono (fun _ _ hω => hω) hDeterminedBy⟩
  set B' : SampleDomain → ZMod Q := fun o => B o + ((χ (X o)).val : ZMod Q) with hB'
  have hBPrimeXNondeg : Uniform2 (pair2 B' X) := by
    let e : ZMod Q × Δ ≃ ZMod Q × Δ :=
      { toFun := fun p => (p.1 + ((χ p.2).val : ZMod Q), p.2)
        invFun := fun p => (p.1 - ((χ p.2).val : ZMod Q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact Uniform2.comp hBXNondeg (PrimeCoordinates.uniform_fibers_equiv e)
  have hNondegRename : Uniform2 B' := (nondegenerate_pair_iff.1 hBPrimeXNondeg).1
  have hB'X : Indep B' X := (nondegenerate_pair_iff.1 hBPrimeXNondeg).2.2
  have hBoxDistLeDelta : dist (ballData.Y B ⊞₂ y.Y X) (ballData.Y B' ⊞₂ y.Y X) ≤ δ := h.2 B X hBXNondeg
  have hδ : 0 ≤ δ := le_trans dist_nonneg hBoxDistLeDelta
  have hShiftLift2 : shift2 B (lift2 X') = B' := by
    funext o
    simp [shift2, lift2, hB', hX']
  have hc := ζ.cell Q hQ hLogQLe yPrime2 B X' hBXPrimeNondeg
  rw [hShiftLift2] at hc
  set F : w.A.M.F := partitionValue w.A.toEquivariantModel B with hF
  have hFPolar : InFixedPolar F := polar_partitionElement hBNondeg2.1
  have hFixed9 : Invariant2 B F := partitionElement_fixedByStabilizer hBNondeg2.1
  have hStackBPolar : InFixedPolar (ballData.Y B) := polar_of_firstMoment_eq_zero (A := w.A) (ballData.mean B hBNondeg2)
  have hStackBoxFPolar : InFixedPolar (ballData.Y B ⊞₂ F) := by
    refine polar_of_firstMoment_eq_zero (A := w.A) ?_
    rw [Filtration2.degree_box, ballData.mean B hBNondeg2, hFPolar.mean2, add_zero]
  have hFixed : Invariant2 X (ζ.Y X') := IndependentSums.fixed_by_stabilizer_of_determined_by hDeterminedBy (ζ.fix X' hXPrimeNondeg)
  have hInnerProductFormula := (indep_product_formulas hBX hStackBPolar hFPolar hStackBoxFPolar (ballData.fix B hBNondeg2) hFixed9 (y.fix X hX) hFixed).2.1
  have hProductPairing := (indep_product_formulas hBX hStackBPolar hFPolar hStackBoxFPolar (ballData.fix B hBNondeg2) hFixed9 (y.fix X hX) (IndependentSums.fixedByStabilizer_zero X)).2.1
  rw [box_zero, inner_zero_right2, add_zero] at hProductPairing
  have hStackBPrimePolar : InFixedPolar (ballData.Y B') := polar_of_firstMoment_eq_zero (A := w.A) (ballData.mean B' hNondegRename)
  have hPrimeStackBPrimePolar : InFixedPolar (yPrime2.Y B') := polar_of_firstMoment_eq_zero (A := w.A) (yPrime2.mean B' hNondegRename)
  have hPairBoxPolar : InFixedPolar (ballData.Y B' ⊞₂ yPrime2.Y B') := by
    refine polar_of_firstMoment_eq_zero (A := w.A) ?_
    rw [Filtration2.degree_box, ballData.mean B' hNondegRename, yPrime2.mean B' hNondegRename, add_zero]
  have hPrimeProductFormula := (indep_product_formulas hB'X hStackBPrimePolar hPrimeStackBPrimePolar hPairBoxPolar (ballData.fix B' hNondegRename) (yPrime2.fix B' hNondegRename) (y.fix X hX)
    (IndependentSums.fixedByStabilizer_zero X)).2.1
  rw [box_zero, inner_zero_right2, add_zero] at hPrimeProductFormula
  set Y := ballData.Y B ⊞₂ y.Y X with hY
  have one_le_I_two := abs_inner_sub_le_norm_mul_dist Y (yPrime2.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F)
  have alpha_add_three_le_two_pow_I_two := inner_box_left_of_compatible Y (yPrime2.Y B') F
  have hInnerDiffBound := abs_inner_sub_le_norm_mul_dist (yPrime2.Y B') Y (ballData.Y B' ⊞₂ y.Y X)
  rw [inner_comm (yPrime2.Y B') Y, inner_comm (yPrime2.Y B') (ballData.Y B' ⊞₂ y.Y X), hPrimeProductFormula] at hInnerDiffBound
  have hThetaSpec := ballData.abs_inner_sub_le_norm_mul_dist w yPrime2 hNondegRename
  have hYPrimeSpec := yPrime2.normSq_sub_crossEnergy_le w hNondegRename
  have hPrimeStackNormBound : norm2 (yPrime2.Y B') ≤ 2 * scaledRoot := by
    have h0 := normOf_nonneg (yPrime2.Y B')
    have h1 := (abs_le.1 hYPrimeSpec).2
    nlinarith
  have hYNormBound : norm2 Y ≤ 3 * √sc.T := by
    have h1 := IndependentSums.norm_box_le_add (ballData.Y B) (y.Y X)
    have h2 := ballData.norm_le_of_boundedBy w hBNondeg2
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have P1' : pairing2 Y (ζ.Y X' ⊞₂ F) = pairing2 (ballData.Y B) F + pairing2 (y.Y X) (ζ.Y X') := by
    rw [box_comm (ζ.Y X') F]
    exact hInnerProductFormula
  rw [P1'] at one_le_I_two
  have hNormMulDistLe : norm2 Y * dist (yPrime2.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T / sc.T := by
    calc norm2 Y * dist (yPrime2.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T * (1 / sc.T) :=
          mul_le_mul hYNormBound hc dist_nonneg (by positivity)
      _ = 3 * √sc.T / sc.T := by ring
  have hPrimeNormMulDistLe : norm2 (yPrime2.Y B') * dist Y (ballData.Y B' ⊞₂ y.Y X) ≤ 2 * scaledRoot * δ :=
    mul_le_mul hPrimeStackNormBound hBoxDistLeDelta dist_nonneg (by linarith)
  have hLowDigitSum2 : lowDigitSum sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hLowDigitSum2]
  have a1 := abs_le.1 one_le_I_two
  have a3 := abs_le.1 hInnerDiffBound
  have hAbsBounds := abs_le.1 hThetaSpec
  have hDeltaMulNonneg : 0 ≤ δ * scaledRoot := mul_nonneg hδ (by linarith)
  linarith [a1.1, a1.2, a3.1, a3.2, hAbsBounds.1, hAbsBounds.2]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 400000 in
theorem gram_lower_bound_stack (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {scaledRoot : ℝ} (hOneLeLevel : 1 ≤ scaledRoot)
    (hNormLe19 : scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ)) {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {as primeWeights : σ → ℕ → ℝ → ℝ≥0} (hga : ∀ α, crossEnergy sc.n (as α) (as α) ≤ scaledRoot ^ 2)
    (hgg : ∀ α, crossEnergy sc.n (primeWeights α) (primeWeights α) ≤ scaledRoot ^ 2)
    (ballData : ∀ α, w.VanishingWeights sc (Q α) (as α)) (y : StructuralData w (∀ α, ZMod (q α)))
    (hy : ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → norm2 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ}
    (h : Le liftAdd (StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData) y (δ * √(Fintype.card σ)))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (yPrime2 : ∀ α, w.VanishingWeights sc (Q α) (primeWeights α)) {ζ : ∀ α, CellStableFamily w sc (q α) (primeWeights α)}
    (hζ : ∀ α, CellApproximationBounds (ζ α)) {X : SampleDomain → ∀ α, ZMod (q α)} (hX : Uniform2 X) :
    ∑ α, crossEnergy sc.n (as α) (primeWeights α) - (lowDigitSum sc 1 + 10 * δ * scaledRoot) * Fintype.card σ ≤
      pairing2 (y.Y X) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) := by
  classical
  obtain ⟨hTHuge, -, hETLeOne⟩ := hT
  obtain ⟨hLiftSmulL, hSmallErrorBound⟩ := IndependentSums.small sc.T sc.e hTHuge hETLeOne
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTHuge
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  clear hTHuge
  have hSmallPowLeHalf : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := IndependentSums.rpow_one_div_thousand_le_half hHundredLeT
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have hNNonneg : 0 ≤ N := Nat.cast_nonneg _
  have hsN : √N ≤ N := IndependentSums.sqrt_nat_le_self _
  have hSqrtMulSelf : √N * √N = N := Real.mul_self_sqrt hNNonneg
  have hSqrtNNonneg : 0 ≤ √N := Real.sqrt_nonneg N
  have hSqrtTNonneg : 0 ≤ √sc.T := Real.sqrt_nonneg _
  obtain ⟨B, hBNondeg2, hBX⟩ := PrimeCoordinates.exists_nondegenerate_indep (∀ α, ZMod (Q α)) hX.1
  have hBXNondeg : Uniform2 (pair2 B X) := nondegenerate_pair_iff.2 ⟨hBNondeg2, hX, hBX⟩
  set B' : SampleDomain → ∀ α, ZMod (Q α) := fun o => liftAdd (B o) (X o) with hB'
  have hBPrimeXNondeg : Uniform2 (pair2 B' X) := by
    let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (liftAdd p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => by ext α <;> simp [liftAdd]
        right_inv := fun p => by ext α <;> simp [liftAdd] }
    exact Uniform2.comp hBXNondeg (PrimeCoordinates.uniform_fibers_equiv e)
  have hNondegRename : Uniform2 B' := (nondegenerate_pair_iff.1 hBPrimeXNondeg).1
  have hB'X : Indep B' X := (nondegenerate_pair_iff.1 hBPrimeXNondeg).2.2
  have hBc := (nondegenerate_family_iff (E := fun α ω => B ω α)).1 hBNondeg2
  have hBPrimeFamily := (nondegenerate_family_iff (E := fun α ω => B' ω α)).1 hNondegRename
  have hBXNondeg2 : Uniform2 (fun ω α => (B ω α, X ω α)) :=
    Uniform2.comp hBXNondeg (PrimeCoordinates.uniform_fibers_equiv
      ({ toFun := fun p α => (p.1 α, p.2 α)
         invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (Q α) × ZMod (q α)))
  obtain ⟨hPairsNondeg, hPairsIndep⟩ := (nondegenerate_family_iff (E := fun α ω => (B ω α, X ω α))).1 hBXNondeg2
  have hXNondeg : ∀ α, Uniform2 fun o => X o α := fun α => (nondegenerate_pair_iff.1 (hPairsNondeg α)).2.1
  have hBoxDistLeDelta : dist ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B ⊞₂ y.Y X)
      ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ y.Y X) ≤ δ * √N := h.2 B X hBXNondeg
  have hδ : 0 ≤ δ * √N := le_trans dist_nonneg hBoxDistLeDelta
  have hDeltaMulNonneg : 0 ≤ δ * N := by
    by_cases hN' : N = 0
    · simp [hN']
    · have hpos : 0 < √N := Real.sqrt_pos.2 (lt_of_le_of_ne hNNonneg (Ne.symm hN'))
      have h0 : 0 * √N ≤ δ * √N := by simpa using hδ
      exact mul_nonneg (le_of_mul_le_mul_right h0 hpos) hNNonneg
  set F : w.A.M.F := partitionValue w.A.toEquivariantModel B with hF
  have hFPolar : InFixedPolar F := polar_partitionElement hBNondeg2.1
  have hFixed9 : Invariant2 B F := partitionElement_fixedByStabilizer hBNondeg2.1
  have hStackBPolar : InFixedPolar ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B) :=
    polar_of_firstMoment_eq_zero (A := w.A) ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).mean B hBNondeg2)
  have hStackBoxFPolar : InFixedPolar ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B ⊞₂ F) := by
    refine polar_of_firstMoment_eq_zero (A := w.A) ?_
    rw [Filtration2.degree_box, (StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).mean B hBNondeg2, hFPolar.mean2, add_zero]
  have hInnerProductFormula := (indep_product_formulas hBX hStackBPolar hFPolar hStackBoxFPolar ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).fix B hBNondeg2) hFixed9
    (y.fix X hX) ((StructuralData.stack fun α => (ζ α).toStructuralData).fix X hX)).2.1
  have hProductPairing := (indep_product_formulas hBX hStackBPolar hFPolar hStackBoxFPolar ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).fix B hBNondeg2) hFixed9
    (y.fix X hX) (IndependentSums.fixedByStabilizer_zero X)).2.1
  rw [box_zero, inner_zero_right2, add_zero] at hProductPairing
  have hStackBPrimePolar : InFixedPolar ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B') :=
    polar_of_firstMoment_eq_zero (A := w.A) ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).mean B' hNondegRename)
  have hPrimeStackBPrimePolar : InFixedPolar ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') :=
    polar_of_firstMoment_eq_zero (A := w.A) ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).mean B' hNondegRename)
  have hPairBoxPolar : InFixedPolar ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂
      (StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') := by
    refine polar_of_firstMoment_eq_zero (A := w.A) ?_
    rw [Filtration2.degree_box, (StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).mean B' hNondegRename,
      (StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).mean B' hNondegRename, add_zero]
  have hPrimeProductFormula := (indep_product_formulas hB'X hStackBPrimePolar hPrimeStackBPrimePolar hPairBoxPolar ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).fix B' hNondegRename)
    ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).fix B' hNondegRename) (y.fix X hX) (IndependentSums.fixedByStabilizer_zero X)).2.1
  rw [box_zero, inner_zero_right2, add_zero] at hPrimeProductFormula
  have hCoordBPrimeMem : ∀ α, (ballData α).Y (fun o => B' o α) ∈ stabilizerSlice w.A (fun o => B' o α) :=
    fun α => ⟨(ballData α).fix _ (hBPrimeFamily.1 α), (ballData α).mean _ (hBPrimeFamily.1 α)⟩
  have hPrimeCoordBPrimeMem : ∀ α, (yPrime2 α).Y (fun o => B' o α) ∈ stabilizerSlice w.A (fun o => B' o α) :=
    fun α => ⟨(yPrime2 α).fix _ (hBPrimeFamily.1 α), (yPrime2 α).mean _ (hBPrimeFamily.1 α)⟩
  have hGramEq : pairing2 ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B') ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') =
      ∑ α, pairing2 ((ballData α).Y fun o => B' o α) ((yPrime2 α).Y fun o => B' o α) :=
    IndependentSums.gram_boxSum_of_indep hBPrimeFamily.2 hCoordBPrimeMem hPrimeCoordBPrimeMem
  have hNormSqYPrime : norm2 ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') ^ 2 =
      ∑ α, norm2 ((yPrime2 α).Y fun o => B' o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact IndependentSums.gram_boxSum_of_indep hBPrimeFamily.2 hPrimeCoordBPrimeMem hPrimeCoordBPrimeMem
  have hCoordBMem : ∀ α, (ballData α).Y (fun o => B o α) ∈ stabilizerSlice w.A (fun o => B o α) :=
    fun α => ⟨(ballData α).fix _ (hBc.1 α), (ballData α).mean _ (hBc.1 α)⟩
  have hNormSqTheta : norm2 ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B) ^ 2 =
      ∑ α, norm2 ((ballData α).Y fun o => B o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact IndependentSums.gram_boxSum_of_indep hBc.2 hCoordBMem hCoordBMem
  have hcell : ∀ α, dist ((yPrime2 α).Y (fun o => B' o α) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => B o α))
      ((ζ α).Y (fun o => X o α) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => B o α)) ≤ 1 / sc.T := by
    intro α
    have hc := (ζ α).cell (Q α) (hQ α) ((hLogQBound4 α).trans hSmallPowLeHalf) (yPrime2 α) (fun o => B o α) (fun o => X o α) (hPairsNondeg α)
    have hShiftLift2 : shift2 (fun o => B o α) (lift2 fun o => X o α) = fun o => B' o α := by
      funext o
      simp [shift2, lift2, hB', liftAdd]
    rwa [hShiftLift2] at hc
  have hBPrimeDet : ∀ α, determinedBy (fun o => B' o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    simp [hB', liftAdd, hω.1, hω.2]
  have hBDet : ∀ α, determinedBy (fun o => B o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have hXDet : ∀ α, determinedBy (fun o => X o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.2
  have mu : ∀ α, (yPrime2 α).Y (fun o => B' o α) ∈ stabilizerSlice w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨IndependentSums.fixed_by_stabilizer_of_determined_by (hBPrimeDet α) ((yPrime2 α).fix _ (hBPrimeFamily.1 α)), (yPrime2 α).mean _ (hBPrimeFamily.1 α)⟩
  have hBElemMem : ∀ α, partitionValue w.A.toEquivariantModel (fun o => B o α) ∈ stabilizerSlice w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨IndependentSums.fixed_by_stabilizer_of_determined_by (hBDet α) (partitionElement_fixedByStabilizer (hBc.1 α).1), (polar_partitionElement (hBc.1 α).1).mean2⟩
  have hXElemMem : ∀ α, (ζ α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨IndependentSums.fixed_by_stabilizer_of_determined_by (hXDet α) ((ζ α).fix _ (hXNondeg α)), (ζ α).mean _ (hXNondeg α)⟩
  have hFEq : F = coneSum Finset.univ (fun α => partitionValue w.A.toEquivariantModel (fun o => B o α)) :=
    (finset_box_sum_partition_eq_joint w.A hBc.2 (fun α => (hBc.1 α).1)).symm
  have hYPrimeAddF : (StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ F =
      coneSum Finset.univ (fun α => (yPrime2 α).Y (fun o => B' o α) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => B o α)) := by
    rw [hFEq]
    exact (ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep w.A hPairsIndep mu hBElemMem).2
  have hZetaAddF : (StructuralData.stack fun α => (ζ α).toStructuralData).Y X ⊞₂ F =
      coneSum Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => B o α)) := by
    rw [hFEq]
    exact (ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep w.A hPairsIndep hXElemMem hBElemMem).2
  have hBoxBound := (ZeroEstimates.dist_sq_and_box_sum_of_mutually_indep w.A hPairsIndep (fun α => (tangent_realization_stabilizer_slice w.A _).box _ (mu α) _ (hBElemMem α))
    (fun α => (tangent_realization_stabilizer_slice w.A _).box _ (hXElemMem α) _ (hBElemMem α))).1
  have hDistBound : dist ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ F)
      ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X ⊞₂ F) ≤ √N / sc.T := by
    rw [hYPrimeAddF, hZetaAddF]
    have hs : ∑ α, dist ((yPrime2 α).Y (fun o => B' o α) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => B o α))
        ((ζ α).Y (fun o => X o α) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => B o α)) ^ 2 ≤ N * (1 / sc.T) ^ 2 := by
      calc _ ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
        _ = N * (1 / sc.T) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← hBoxBound] at hs
    have hc0 : 0 ≤ √N / sc.T := div_nonneg hSqrtNNonneg hTPos4.le
    have hcs : (√N / sc.T) ^ 2 = N * (1 / sc.T) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hNNonneg]
      ring
    have hDistNonneg := dist_nonneg (x := coneSum Finset.univ (fun α => (yPrime2 α).Y (fun o => B' o α) ⊞₂
      partitionValue w.A.toEquivariantModel (fun o => B o α))) (y := coneSum Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂
      partitionValue w.A.toEquivariantModel (fun o => B o α)))
    nlinarith
  have hPrimeStackNormBound : norm2 ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') ≤ 2 * scaledRoot * √N := by
    have hs1 : ∑ α, norm2 ((yPrime2 α).Y fun o => B' o α) ^ 2 ≤ N * (4 * scaledRoot ^ 2) := by
      calc _ ≤ ∑ _α : σ, 4 * scaledRoot ^ 2 := Finset.sum_le_sum fun α _ => by
            have h1 := (abs_le.1 ((yPrime2 α).normSq_sub_crossEnergy_le w (hBPrimeFamily.1 α))).2
            have h2 := hgg α
            nlinarith
        _ = N * (4 * scaledRoot ^ 2) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← hNormSqYPrime] at hs1
    have h0 := normOf_nonneg ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B')
    have hc0 : 0 ≤ 2 * scaledRoot * √N := mul_nonneg (by linarith) hSqrtNNonneg
    nlinarith
  have hStackNormBound : norm2 ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B) ≤ 2 * √N * √sc.T := by
    have hs1 : ∑ α, norm2 ((ballData α).Y fun o => B o α) ^ 2 ≤ N * (4 * sc.T) := by
      calc _ ≤ ∑ _α : σ, 4 * sc.T := Finset.sum_le_sum fun α _ => by
            have h1 := (ballData α).norm_le_of_boundedBy w (hBc.1 α)
            have h2 := normOf_nonneg ((ballData α).Y fun o => B o α)
            have h3 := Real.sq_sqrt hTPos4.le
            nlinarith
        _ = N * (4 * sc.T) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← hNormSqTheta] at hs1
    have h0 := normOf_nonneg ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B)
    have hc0 : 0 ≤ 2 * √N * √sc.T := by positivity
    have hsq : (2 * √N * √sc.T) ^ 2 = N * (4 * sc.T) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hNNonneg, Real.sq_sqrt hTPos4.le]
      ring
    have h4 := Real.sqrt_le_sqrt hs1
    rwa [Real.sqrt_sq h0, ← hsq, Real.sqrt_sq hc0] at h4
  set Y := (StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B ⊞₂ y.Y X with hY
  have hYNormBound : norm2 Y ≤ 2 * √N * √sc.T + √sc.T := by
    have h1 := IndependentSums.norm_box_le_add ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B) (y.Y X)
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have hNormMulDistLe : norm2 Y * dist ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ F)
      ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X ⊞₂ F) ≤ 3 * N * √sc.T / sc.T := by
    calc _ ≤ (2 * √N * √sc.T + √sc.T) * (√N / sc.T) := mul_le_mul hYNormBound hDistBound dist_nonneg (by positivity)
      _ = (2 * (√N * √N) + √N) * √sc.T / sc.T := by ring
      _ ≤ 3 * N * √sc.T / sc.T := by
        rw [hSqrtMulSelf]
        gcongr
        linarith
  have hPrimeNormMulDistLe : norm2 ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') *
      dist Y ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ y.Y X) ≤ 2 * scaledRoot * δ * N := by
    calc _ ≤ 2 * scaledRoot * √N * (δ * √N) := mul_le_mul hPrimeStackNormBound hBoxDistLeDelta dist_nonneg (mul_nonneg (by linarith) hSqrtNNonneg)
      _ = 2 * scaledRoot * δ * (√N * √N) := by ring
      _ = 2 * scaledRoot * δ * N := by rw [hSqrtMulSelf]
  have hsum : ∑ α, crossEnergy sc.n (as α) (primeWeights α) - N * (100 * sc.e * sc.T) ≤
      ∑ α, pairing2 ((ballData α).Y fun o => B' o α) ((yPrime2 α).Y fun o => B' o α) := by
    have h1 : ∑ α, (crossEnergy sc.n (as α) (primeWeights α) - 100 * sc.e * sc.T) ≤
        ∑ α, pairing2 ((ballData α).Y fun o => B' o α) ((yPrime2 α).Y fun o => B' o α) :=
      Finset.sum_le_sum fun α _ => by
        have := (abs_le.1 ((ballData α).abs_inner_sub_le_norm_mul_dist w (yPrime2 α) (hBPrimeFamily.1 α))).1
        linarith
    rw [Finset.sum_sub_distrib] at h1
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] using h1
  have P1' : pairing2 Y ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X ⊞₂ F) =
      pairing2 ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B) F + pairing2 (y.Y X) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) := by
    rw [box_comm _ F]
    exact hInnerProductFormula
  have one_le_I_two := abs_inner_sub_le_norm_mul_dist Y ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ F)
    ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X ⊞₂ F)
  rw [P1'] at one_le_I_two
  have alpha_add_three_le_two_pow_I_two := inner_box_left_of_compatible Y ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') F
  have hInnerDiffBound := abs_inner_sub_le_norm_mul_dist ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') Y
    ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ y.Y X)
  rw [inner_comm _ Y, inner_comm _ ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ y.Y X), hPrimeProductFormula, hGramEq] at hInnerDiffBound
  have hLowDigitSum2 : lowDigitSum sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hLowDigitSum2]
  have a1 := abs_le.1 one_le_I_two
  have a3 := abs_le.1 hInnerDiffBound
  have hDeltaNLNonneg : 0 ≤ δ * N * scaledRoot := mul_nonneg hDeltaMulNonneg (by linarith)
  have hScaledBound := mul_le_mul_of_nonneg_right hSmallErrorBound hNNonneg
  have t2 : pairing2 Y ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') + pairing2 ((StructuralData.stack fun α => (ballData α).toRationalApproximantFamily.toStructuralData).Y B) F ≤
      pairing2 Y ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B' ⊞₂ F) := by
    rw [← hProductPairing]
    exact alpha_add_three_le_two_pow_I_two
  have t1 := a1.2
  have hA3Left := a3.1
  have hSumBound : ∑ α, crossEnergy sc.n (as α) (primeWeights α) - N * (100 * sc.e * sc.T) - 2 * scaledRoot * δ * N ≤
      pairing2 Y ((StructuralData.stack fun α => (yPrime2 α).toRationalApproximantFamily.toStructuralData).Y B') := by linarith
  have hSumBoundSqrt : ∑ α, crossEnergy sc.n (as α) (primeWeights α) - N * (100 * sc.e * sc.T) - 2 * scaledRoot * δ * N - 3 * N * √sc.T / sc.T ≤
      pairing2 (y.Y X) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) := by linarith
  linear_combination hSumBoundSqrt + hScaledBound + 8 * hDeltaNLNonneg

end ZetaTheory.PrimePowerApproximation
