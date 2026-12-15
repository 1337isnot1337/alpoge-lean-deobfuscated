/- Reading edition
Bounds the step-scale error budget under admissible parameters with explicit logarithmic
powers, then combines initial inputs and stage reductions to establish the expansion
weighted bound reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section
variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n}

private theorem weighted_error_le_affine_height_margin (h : K.Admissible6) {ℓ N X₀ yZero : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hExpand : ℓ ≤ K.L) (hXZero2 : 0 ≤ X₀) (hProductBound : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hYNonneg2 : 0 ≤ yZero) (hYZeroBound : yZero ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.invLogPow 50 * X₀ + K.invLogPow 60 * (yZero + 2 * (N * K.invLogPow 50)) + 1) ≤
      N * ((K.invLogPow 9 - 2 * K.invLogPow 10) * K.lam * K.J) := by
  have hIndexJ := h.j_pos
  have hLamBound := h.eventually_lam_pos
  have hQ := h.qpow_pos
  have hL := h.L_pos
  have hNBound : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg hNBound (mul_nonneg hLamBound.le hIndexJ.le)
  have hScaleEight : (K.Q : ℝ) ^ 8 * K.invLogPow 50 = K.invLogPow 42 :=
    h.Q_pow_mul_invLogPow (a := 8) (i := 42) (j := 50) (by norm_num)
  have hScaleThirtyOne : (K.Q : ℝ) ^ 31 * K.invLogPow 73 = K.invLogPow 42 :=
    h.Q_pow_mul_invLogPow (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.invLogPow 60 = K.invLogPow 73 * K.J := ValueContext.Admissible6.L_mul_invLogPow 60
  have b₁ : ℓ * (N * K.invLogPow 50 * X₀) ≤ K.invLogPow 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hExpand hXZero2).trans hProductBound
    calc ℓ * (N * K.invLogPow 50 * X₀) = (N * K.invLogPow 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.invLogPow 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg hNBound (h.errorBound_pos 50).le)
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) / 2 := by rw [← hScaleEight]; ring
  have b₂ : ℓ * (K.invLogPow 60 * (yZero + 2 * (N * K.invLogPow 50))) ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := by
    have hEtaBound : K.invLogPow 50 ≤ K.lam := (h.errorBound_antitone (Nat.zero_le 50)).trans_eq ValueContext.Admissible6.invLogPow_zero
    have hBounds2 : yZero + 2 * (N * K.invLogPow 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hEtaBound hNBound
      linarith
    have hQBound : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.hundred_mul_pow_le_pow (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.one_le_Q2]
    have hScaleSixty := (h.errorBound_pos 60).le
    have hErrorSeventyThree := (h.errorBound_pos 73).le
    calc ℓ * (K.invLogPow 60 * (yZero + 2 * (N * K.invLogPow 50)))
        ≤ K.L * (K.invLogPow 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hExpand (mul_le_mul_of_nonneg_left hBounds2 hScaleSixty)
            (mul_nonneg hScaleSixty (add_nonneg hYNonneg2
              (mul_nonneg zero_le_two (mul_nonneg hNBound (h.errorBound_pos 50).le)))) hL.le
      _ = (K.invLogPow 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.invLogPow 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.invLogPow 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.invLogPow 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQBound hErrorSeventyThree) hP
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) := by rw [← hScaleThirtyOne]; ring
  have b₃ : ℓ ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := by
    have hJRel : K.L ≤ K.J := div_le_self hIndexJ.le (h.one_le_lam_pow 13)
    have h1 : 1 ≤ K.invLogPow 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le_invLogPow (by norm_num)) hN) h.eventually_one_le_lam
    calc ℓ ≤ K.J := hExpand.trans hJRel
      _ ≤ (K.invLogPow 42 * N * K.lam) * K.J := le_mul_of_one_le_left hIndexJ.le h1
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.invLogPow 10 + 3 * K.invLogPow 42 ≤ K.invLogPow 9 := by
    have c₁ := h.hundred_mul_invLogPow_le (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_invLogPow_le (i := 41) (j := 42) (by norm_num)
    have c₃ := h.errorBound_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.errorBound_pos 9, h.errorBound_pos 10, h.errorBound_pos 42]
  have hmP := mul_le_mul_of_nonneg_right hm hP
  have hErrorMulNonneg : 0 ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := mul_nonneg (h.errorBound_pos 42).le hP
  have hsplit : ℓ * (N * K.invLogPow 50 * X₀ + K.invLogPow 60 * (yZero + 2 * (N * K.invLogPow 50)) + 1) =
      ℓ * (N * K.invLogPow 50 * X₀) + ℓ * (K.invLogPow 60 * (yZero + 2 * (N * K.invLogPow 50))) + ℓ := by ring
  have hgoal : N * ((K.invLogPow 9 - 2 * K.invLogPow 10) * K.lam * K.J) =
      K.invLogPow 9 * (N * (K.lam * K.J)) - 2 * (K.invLogPow 10 * (N * (K.lam * K.J))) := by ring
  have hMassAux2 : 2 * (K.invLogPow 10 * (N * (K.lam * K.J))) + 3 * (K.invLogPow 42 * (N * (K.lam * K.J))) ≤
      K.invLogPow 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.invLogPow 10 + 3 * K.invLogPow 42) * (N * (K.lam * K.J)) =
        2 * (K.invLogPow 10 * (N * (K.lam * K.J))) + 3 * (K.invLogPow 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem step_scale_estimate_reduction : expansionLowerBoundReduction := by
  intro initialInput hInitialConsequence initialStep hBaseStage hStageReduction secondConsequence A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have degreeBound3 := initialInput K dep τ h hs
  have restrictToGenericFiber := hInitialConsequence K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have hlog : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hEllNonneg : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlog
  have hExpand : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.xs2.1])
  obtain ⟨a, haLower3, haUpper, haAux8, haSpec3⟩ :=
    initialStep K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hLocalFactorNetwork : K.WittRepresentable R.Z (K.importedIteratedJumpAckermannBound (LayeredIndex K dep)) a y (N * K.invLogPow 50) 10 (K.Q ^ 10) :=
    hBaseStage K h (base_proof K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hCoordFamily.1 degreeBound3.three_injective degreeBound3.kind.2
      haLower3 haUpper hy
  have weightedColumnBlocks : K.S.StructuralData R.Z ((10 : ℕ) * K.π) :=
    ((hStageReduction K h).2 R.Z (budget K dep τ) R.hCoordFamily degreeBound3.card.1).1 (fun α => (degreeBound3.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.hundred_mul_pow_le_pow_nat (i := 10) (j := 59) (by norm_num)
    have h2 := h.one_le_Q_pow 10
    omega
  have dst := (secondConsequence K h R.Z (K.importedIteratedJumpAckermannBound (LayeredIndex K dep)) a (prodA K dep τ) y R.y₀ (N * K.invLogPow 50) (K.invLogPow 60)
    10 100 (K.Q ^ 10) 1 weightedColumnBlocks hLocalFactorNetwork R.initial2 le_rfl (by norm_num) hc).2.1
  have busemannSlope := ((A.bracket2 q).inner_le_busemann y ((m : ℝ≥0) • R.y₀)).1
  rw [Filtration2.truncation_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at busemannSlope
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * pairing2 y.center2 R.y₀.center2) ≤
      Real.log ((q : ℕ) : ℝ) * (A.bracket2 q).b y (R.point2 q m) :=
    mul_le_mul_of_nonneg_left busemannSlope hlog
  have hXZero2 : 0 ≤ hRelation3 K.S (prodA K dep τ) 0 := by unfold hRelation3; exact Real.sqrt_nonneg _
  have hYNonneg2 : 0 ≤ hRelation3 K.S a 0 := by unfold hRelation3; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (product_le_sections K.S (fun x => (a x : ℝ))
      (fun x => (prodA K dep τ x : ℝ)) - (N * K.invLogPow 50 * hRelation3 K.S (prodA K dep τ) 0 +
        K.invLogPow 60 * (hRelation3 K.S a 0 + 2 * (N * K.invLogPow 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * pairing2 y.center2 R.y₀.center2 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hEllNonneg
  have hSumLe := weighted_error_le_affine_height_margin h (N := N) (Nat.one_le_cast.2 hN) hEllNonneg hExpand hXZero2 restrictToGenericFiber.all hYNonneg2 haAux8
  linarith [haSpec3, hI, hb, hSumLe]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
