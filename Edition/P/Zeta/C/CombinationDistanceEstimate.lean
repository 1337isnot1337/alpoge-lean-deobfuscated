/- Reading edition
Bounds the squared distance between two combined states from norm and Gram pairing
estimates, and uses it to prove a distance claim with error proportional to the square
root of the size of the larger index set.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.S.ShiftedNormSquareComparison
public import P.Zeta.S.ShearedOrthogonalityPart2
public import P.Zeta.S.ShiftedNodeNormBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def combinationDistanceClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ →
    sc.T ^ C * smallModulus ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 → Real.log modulus7 + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log smallModulus → radius3 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
        ∀ (v : Fin 3) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
          Uniform2 (fun o => (B' o, Z o)) →
            dist ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y
                  (fun o => liftAdd (B' o) (Z o)) ⊞₂ partitionValue w.A.toEquivariantModel B')
              ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') ≤
              C * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt (Fintype.card (GridParameters Φ β r))

theorem dist_sq_le_of_gram_bounds {w : ZeroEstimates.Setup2} (s o F : w.A.M.F) {eA eB crossBound : ℝ}
    (hA : norm2 o ^ 2 ≤ norm2 s ^ 2 + eA) (hB : norm2 s ^ 2 - eB ≤ pairing2 (o ⊞₂ F) s) (hC : pairing2 s F ≤ crossBound) :
    dist (s ⊞₂ F) (o ⊞₂ F) ^ 2 ≤ eA + 2 * eB + 2 * crossBound := by
  have h1 := dist_sq_eq_norm_sq_sub_inner (s ⊞₂ F) (o ⊞₂ F)
  have h2 := normOf_box_sq s F
  have h3 := normOf_box_sq o F
  have h4 := inner_box_left_of_compatible (o ⊞₂ F) s F
  have h5 := inner_box_left_of_compatible F o F
  have hInnerCommSFOF := inner_comm (s ⊞₂ F) (o ⊞₂ F)
  have h7 := inner_comm (o ⊞₂ F) F
  have hFAux := inner_self F
  have hInnerCommOF := inner_comm o F
  linarith

theorem combination_distance : combinationDistanceClaim := by
  obtain ⟨c₁, C₁, h₁⟩ := ShearedNodeEstimates.shiftedNormSqComparison_holds
  obtain ⟨c₂, C₂, h₂⟩ := ShearedNodeEstimates.shearedOrthogonality_holds
  obtain ⟨c₃, C₃, h₃⟩ := ShearedNodeEstimates.shiftedNodeNormBound_holds
  set C' : ℝ := |C₁| + 2 * |C₂| + 2 * |C₃| with hC'
  refine ⟨max c₁ (max c₂ c₃), max (Real.sqrt C') (max C₁ (max C₂ C₃)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ hN hR hQLeAux hq₁ hQ hY hl₁ hl₂ hmThree hRange hmBound hmSpan
    J ζ hζ v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hR₂ := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have hRMonoRight := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hl₂' : Real.log modulus7 ≤ US := by
    have := Real.log_nonneg hOneLeT
    have := Real.log_nonneg ((one_le_pow₀ hOneLeT).trans hR.env.threshold_le_half)
    linarith
  have hQi : ∀ exponent15 : ℝ, exponent15 ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) → sc.T ^ exponent15 * (smallModulus : ℝ) ≤ Q := fun exponent15 hi =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOneLeT hi) (Nat.cast_nonneg _)) hQ
  have hQ₁ := hQi C₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hQ₂ := hQi C₂ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hQiAtCThree := hQi C₃ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hA := h₁ hN hR₁ hQLeAux hq₁ hQ₁ hY hl₁ hl₂' hmThree hRange hmBound hmSpan J ζ hζ v B' Z hU
  have hB := h₂ hN hR₂ hQLeAux hq₁ hQ₂ hY hl₁ hl₂ hmThree hRange hmBound hmSpan J ζ hζ v B' Z hU
  have hC := h₃ hN hRMonoRight hQLeAux hq₁ hQiAtCThree hY hl₁ hl₂' hmThree hRange hmBound hmSpan J ζ hζ v B' Z hU
  clear hY
  have hsq := dist_sq_le_of_gram_bounds _ _ _ hA hB hC
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hM
  have hMNonneg : 0 ≤ M := Nat.cast_nonneg _
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
  have hDigitSumSqMulMNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := mul_nonneg (sq_nonneg _) hMNonneg
  have hCPrimeNonneg : 0 ≤ C' := by positivity
  have key : ∀ d : ℝ, 0 ≤ d →
      d ^ 2 ≤ C₁ * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M + 2 * (C₂ * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M) + 2 * (C₃ * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M) →
      d ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M := by
    intro d hdNonneg hd
    have k₁ : C₁ * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M ≤ |C₁| * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hDigitSumSqMulMNonneg
    have k₂ : C₂ * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M ≤ |C₂| * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hDigitSumSqMulMNonneg
    have k₃ : C₃ * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M ≤ |C₃| * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hDigitSumSqMulMNonneg
    have hK : (Real.sqrt C' * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M) ^ 2 = C' * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hCPrimeNonneg, Real.sq_sqrt hMNonneg]
    have hK0 : 0 ≤ Real.sqrt C' * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M := by positivity
    have hDSqLe : d ^ 2 ≤ (Real.sqrt C' * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M) ^ 2 := by
      have hsplit : (|C₁| + 2 * |C₂| + 2 * |C₃|) * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M = |C₁| * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M +
          2 * (|C₂| * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M) + 2 * (|C₃| * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M) := by ring
      rw [hK, hC', hsplit]; linarith [k₁, k₂, k₃, hd]
    have hDLe : d ≤ Real.sqrt C' * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M := by
      nlinarith [hDSqLe, hdNonneg, hK0]
    exact hDLe.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hLowDigitSumNonneg)
      (Real.sqrt_nonneg _))
  exact key _ dist_nonneg hsq

end ZetaTheory.SieveParams
