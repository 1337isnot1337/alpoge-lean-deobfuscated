/- Reading edition
Enlarges approximation regimes, shows fixed mean-zero elements under constant maps vanish,
and proves coordinate projections of wide preimages are filtered shifted with explicit
radius bounds.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WidePreimageInputPreservation
public import P.Zeta.B.BudgetSplittingInequalities
import P.PrimeCoordinates.F.ForwardGridAndOrbitApproximation
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.LogEstimates2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem bounded_approx_of_path_approx {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R D o : ℝ} (h : HasUniformPathApproximation y R D o) :
    HasUniformBoundedApproximation y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

theorem exists_regime_enlargement {scaleR S₁ δ : ℝ} (hr : ApproxRegime scaleR S₁ δ) (B P E : ℝ) (hP : 0 ≤ P) :
    ∃ S S₂ : ℝ, ApproxRegime S S₂ δ ∧ S₁ ≤ S₂ ∧ B ≤ S₂ ∧
      P * E + P * (S₂ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
  set S₂ : ℝ := max S₁ B with hS₂
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hBase3
  have h1 : S₁ ≤ S₂ := le_max_left _ _
  have hOneLeSTwo : 1 ≤ S₂ := by linarith
  set A : ℝ := 10 ^ 10 * P * max E 0 + 2 * 10 ^ 10 * P * S₂ ^ 6 + S₂ ^ 4 + 10 ^ 6 with hA
  have hMaxENonneg : 0 ≤ max E 0 := le_max_right _ _
  have hSTwoSixNonneg : 0 ≤ S₂ ^ 6 := by positivity
  have hPMulMaxENonneg : 0 ≤ P * max E 0 := mul_nonneg hP hMaxENonneg
  have hPMulSTwoPowSixNonneg : 0 ≤ P * S₂ ^ 6 := mul_nonneg hP hSTwoSixNonneg
  have hMillionLeA : (10 : ℝ) ^ 6 ≤ A := by rw [hA]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S₂) 4]
  have hA1 : 1 ≤ A := by linarith
  have hSTwoPowFourLeA : S₂ ^ 4 ≤ A := by rw [hA]; nlinarith
  have hSTwoLeFourth : S₂ ≤ S₂ ^ 4 := by
    calc S₂ = S₂ ^ 1 := (pow_one _).symm
      _ ≤ S₂ ^ 4 := pow_le_pow_right₀ hOneLeSTwo (by norm_num)
  refine ⟨A ^ 2, S₂, ⟨?_, ?_, ?_, ?_, ?_, hr.hInvLeOne, ?_⟩, h1, le_max_right _ _, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · have : S₂ ^ 8 = (S₂ ^ 4) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) hSTwoPowFourLeA 2
  · calc 1 / S₂ ≤ 1 / S₁ := one_div_le_one_div_of_le (by linarith) h1
      _ ≤ δ := hr.lo_le2
  · obtain ⟨ω, -, -, hω, -⟩ := ZeroEstimates.exists_log_weighting_of_window (x := max (10 ^ 6) ((A ^ 2) ^ 140)) (le_max_left _ _)
    exact ⟨ω, le_trans (le_max_right _ _) hω⟩
  · have hLogALeA : Real.log A ≤ A := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < A)
      linarith
    have hLogASqLeTwoA : Real.log (A ^ 2) ≤ 2 * A := by
      rw [Real.log_pow]; push_cast; linarith
    have hLogASqNonneg : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (by nlinarith)
    have e1 : P * E ≤ P * max E 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hP
    have e2 : P * (S₂ ^ 6 * Real.log (A ^ 2)) ≤ (P * S₂ ^ 6) * (2 * A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hLogASqLeTwoA hPMulSTwoPowSixNonneg
    have hAuxBound21 : 10 ^ 10 * (P * max E 0) ≤ A := by rw [hA]; nlinarith
    have hBound33 : 2 * 10 ^ 10 * (P * S₂ ^ 6) ≤ A := by rw [hA]; nlinarith
    have hScaledPMaxELeASq : 10 ^ 10 * (P * max E 0) ≤ A ^ 2 := by nlinarith
    have hScaledPSTwoPowSixLeASq : 10 ^ 10 * ((P * S₂ ^ 6) * (2 * A)) ≤ A ^ 2 := by nlinarith
    nlinarith

theorem sum_wide_coefficients_le (β : ℝ) (r : ℕ) : ∑ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ) ≤ 1 := by
    intro l
    have hρ : (0 : ℝ) < (shiftedLevelCount β r : ℝ) ∨ (shiftedLevelCount β r : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (shiftedLevelCount β r) with h | h
      · right; simp [h]
      · left; exact_mod_cast h
    unfold levelFraction
    push_cast
    rcases hρ with hρ | hρ
    · rw [div_le_one hρ]
      have : (segmentDegree β r - (l : ℕ) + r : ℕ) ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
      exact_mod_cast this
    · rw [hρ, div_zero]; norm_num
  calc ∑ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ) ≤ ∑ _l : Fin (segmentDegree β r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (segmentDegree β r : ℝ) + 1 := by simp

theorem eq_zero_of_fixed_const_mean_zero {w : ZeroEstimates.Setup2} {Γ : Type} (c : Γ) {p : w.A.M.F} (hm : p.mean2 = 0)
    (hf : Invariant2 (fun _ : SampleDomain => c) p) : p = 0 := by
  have h1 : stabilizerProj (fun _ : SampleDomain => c) p = p :=
    EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 hf (fun v _ => le_rfl) (inner_self _).ge
  rw [stabilizer_proj_const] at h1
  rw [← h1]
  exact (fixed_polar_iff_fixed_proj_eq_zero _).1 (polar_of_mean_zero_of_dimensionProduct w.A.prod hm)

theorem filtered_coordinate_of_empty {w : ZeroEstimates.Setup2} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [IsEmpty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)}
    {R D o scaleR S₁ deltaR z budget5 : ℝ} (hy : HasUniformPathApproximation y R D o) (ho : 0 ≤ o) (hRadiusLe7 : TransferCertificate.ApproxRegime scaleR S₁ deltaR)
    (hBudgetLe2 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (segmentDegree β r + 1) ≤ budget5)
    (v : IntegralProjectivePoint) : HasUniformBoundedApproximation (coordinateSetoid (β := β) v q' (stackScaledComap (β := β) y)) budget5 (200 * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR))) := by
  obtain ⟨X₀, -, -, hXZeroNondegenerate, -⟩ := exists_disjoint_uniform_copy (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hSizePos2 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ hXZeroNondegenerate
    exact AuxiliaryTheory.PrimeCoordinates.ForwardStep.IsRat.radius_nonneg3 hu
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hRadiusLe7.hBase3
  have hδ : 0 ≤ deltaR := le_trans (by positivity) hRadiusLe7.lo_le2
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) := Real.sqrt_nonneg _
  have hW : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hRUpper : R ≤ budget5 := by
    have e1 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := mul_nonneg hs hL
    have e2 : R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ ≤
        200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (segmentDegree β r + 1) := by
      have hAuxBound21 : 0 ≤ R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := by linarith
      have hBound33 : (1 : ℝ) ≤ 200 * ((segmentDegree β r : ℝ) + 1) := by linarith
      nlinarith
    linarith
  have hOLeScaledSqrt : o ≤ 200 * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR)) := by
    have hn : 1 ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    have e1 : o + deltaR ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + deltaR) := le_mul_of_one_le_left (by linarith) hn
    linarith
  have hy' := TransferCertificate.pathApprox_mono hy hRUpper le_rfl hOLeScaledSqrt
  have hy0 : y.Y X₀ = 0 := by
    have hX : X₀ = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := y.mean X₀ hXZeroNondegenerate
    have hf := y.fix X₀ hXZeroNondegenerate
    rw [hX] at hm hf ⊢
    exact eq_zero_of_fixed_const_mean_zero _ hm hf
  intro X hX
  have hYApplyXZero : (coordinateSetoid (β := β) v q' (stackScaledComap (β := β) y)).Y X = 0 := by
    have hXEqDefault : X = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := (coordinateSetoid (β := β) v q' (stackScaledComap (β := β) y)).mean X hX
    have hf := (coordinateSetoid (β := β) v q' (stackScaledComap (β := β) y)).fix X hX
    rw [hXEqDefault] at hm hf ⊢
    exact eq_zero_of_fixed_const_mean_zero _ hm hf
  obtain ⟨u, hu, hd⟩ := hy' X₀ hXZeroNondegenerate
  refine ⟨u, hu.range, ?_⟩
  rw [hYApplyXZero, ← hy0]
  exact hd

theorem filtered_coordinate_of_nonempty {w : ZeroEstimates.Setup2} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] [Nonempty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {R D o scaleR S₁ deltaR z budget5 : ℝ}
    (hN : ParameterSet h η β r k₀) (hy : HasUniformPathApproximation y R D o) (ho : 0 ≤ o) (hRadiusLe7 : TransferCertificate.ApproxRegime scaleR S₁ deltaR)
    (hz : Real.log q ≤ z) (hOneLeZ5 : 1 ≤ z)
    (hS : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁)
    (hBudgetLe2 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (segmentDegree β r + 1) ≤ budget5)
    (i : Fin 3) : HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) y)) budget5
      (200 * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hWeightNonneg10 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hρ : ((shiftedLevelCount β r : ℕ) : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hOneLeRho10 : (1 : ℝ) ≤ shiftedLevelCount β r := by rw [hρ]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hRadiusLe7.hBase3
  have hSOnePos : 0 < S₁ := by linarith
  have hδ : 0 < deltaR := lt_of_lt_of_le (by positivity) hRadiusLe7.lo_le2
  have hδ1 : deltaR ≤ 1 := hRadiusLe7.hInvLeOne
  have hOneLeDeltaSOne : 1 ≤ deltaR * S₁ := by
    have := hRadiusLe7.lo_le2
    rw [div_le_iff₀ hSOnePos] at this
    linarith
  have hLogS1Ge : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hSOnePos]
    have := Real.exp_one_lt_d9
    linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by
    have : 0 < Fintype.card (Φ × Fin (r + 1)) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨X₀, -, -, hXZeroNondegenerate, -⟩ := exists_disjoint_uniform_copy (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hSizePos2 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ hXZeroNondegenerate
    exact AuxiliaryTheory.PrimeCoordinates.ForwardStep.IsRat.radius_nonneg3 hu
  have hCardEqProduct : (Fintype.card (GridParameters Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (segmentDegree β r + 1)), Fintype.card_fin]; push_cast; ring
  obtain ⟨M, hMEqCard⟩ : ∃ M : ℝ, M = (Fintype.card (Φ × Fin (r + 1)) : ℝ) := ⟨_, rfl⟩
  rw [← hMEqCard] at hS hBudgetLe2 hM1 hCardEqProduct
  obtain ⟨s, hSEqSqrt⟩ : ∃ s : ℝ, s = Real.sqrt (M * z) := ⟨_, rfl⟩
  rw [← hSEqSqrt] at hS hBudgetLe2
  have hSSqEqMZ : s ^ 2 = M * z := by rw [hSEqSqrt]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [hSEqSqrt]; exact Real.sqrt_nonneg _
  obtain ⟨σ, hSigmaEqSqrt⟩ : ∃ σ : ℝ, σ = Real.sqrt (M * ((segmentDegree β r : ℝ) + 1) * z) := ⟨_, rfl⟩
  have hOneLeMProduct : 1 ≤ M * ((segmentDegree β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM1 (by linarith)
  have hσ2 : σ ^ 2 = M * ((segmentDegree β r : ℝ) + 1) * z := by rw [hSigmaEqSqrt]; exact Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := by rw [hSigmaEqSqrt, Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le hOneLeMProduct hOneLeZ5
  have hSigmaLeScaledS : σ ≤ s * ((segmentDegree β r : ℝ) + 1) := by
    have hMZNonneg : 0 ≤ M * z := by positivity
    have e1 : σ ^ 2 ≤ (s * ((segmentDegree β r : ℝ) + 1)) ^ 2 := by
      rw [hσ2, mul_pow, hSSqEqMZ]
      have e2 : ((segmentDegree β r : ℝ) + 1) ≤ ((segmentDegree β r : ℝ) + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left e2 hMZNonneg
      linarith
    have hSigmaNonneg : 0 ≤ σ := by linarith
    have hScaledSNonneg : 0 ≤ s * ((segmentDegree β r : ℝ) + 1) := by positivity
    nlinarith
  have hScaledSLeSOne : s * ((segmentDegree β r : ℝ) + 1) ≤ S₁ := by
    have e0 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0 hLogS1Ge
    have e : s * ((segmentDegree β r : ℝ) + 1) ≤ 200 * (R + 1 + s * Real.log S₁) * ((segmentDegree β r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hSigmaLeSOne : σ ≤ S₁ := le_trans hSigmaLeScaledS hScaledSLeSOne
  have hLogSigmaDivDeltaNonneg : 0 ≤ Real.log (σ / deltaR) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hℓ : Real.log (σ / deltaR) ≤ 2 * Real.log S₁ := by
    have h1 : σ / deltaR ≤ S₁ ^ 2 := by
      rw [div_le_iff₀ hδ]
      have e : S₁ ≤ S₁ * (deltaR * S₁) := le_mul_of_one_le_right hSOnePos.le hOneLeDeltaSOne
      have e' : S₁ * (deltaR * S₁) = S₁ ^ 2 * deltaR := by ring
      linarith
    calc Real.log (σ / deltaR) ≤ Real.log (S₁ ^ 2) := Real.log_le_log (div_pos (by linarith) hδ) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_pow]; push_cast; ring
  obtain ⟨S, S₂, hSqBound, -, hSAux9, hSConclusion⟩ := exists_regime_enlargement hRadiusLe7
    ((shiftedLevelCount β r : ℝ) * (((segmentDegree β r : ℝ) + 1) * (R + 1)) + 1 +
      20 * ((shiftedLevelCount β r : ℝ) + 1) * σ * (1 + Real.log (σ / deltaR)) + segmentDegree β r + 2 + shiftedLevelCount β r + σ)
    (((shiftedLevelCount β r : ℝ) + 1) * ((segmentDegree β r : ℝ) + 1 + 1) * ((segmentDegree β r : ℝ) + 4)) (max D 0) (by positivity)
  obtain ⟨f1, f2, hMulFactorialLeScale, hConstraint, hSpec, hWeight, hPowLe⟩ := regime_parameter_bounds2 hρ hr1 hWeightNonneg10 hSizePos2 hδ1 hσ1 hLogSigmaDivDeltaNonneg hSAux9
  have hS0 : 0 ≤ S := by have := hSqBound.hHundredLe7; linarith
  have hSTwoPowSixNonneg : 0 ≤ S₂ ^ 6 := by have := hSqBound.hBase3; positivity
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by have := hSqBound.hHundredLe7; linarith)
  obtain ⟨g1, g2, hGSpec⟩ := budget_split_bounds (a := S₂ ^ 6) (b := Real.log S) hOneLeRho10 hWeightNonneg10 (le_max_left D 0)
    (le_max_right D 0) hSTwoPowSixNonneg hLogSNonneg hS0 hSConclusion
  have h1 := WidePreimageInputs.widePreimage_preserves_inputs (β := β) hSqBound f1 g1 hy
  have hsum := sum_wide_coefficients_le β r
  have hCoeffSumNonneg : 0 ≤ ∑ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ) :=
    Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  have hWeightedSumUpper : (∑ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ)) * D + ((segmentDegree β r : ℝ) + 1) * S₂ ^ 6 * Real.log S ≤
      ((segmentDegree β r : ℝ) + 1) * max D 0 + ((segmentDegree β r : ℝ) + 1) * S₂ ^ 6 * Real.log S := by
    have : (∑ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ)) * D ≤ ((segmentDegree β r : ℝ) + 1) * max D 0 :=
      calc (∑ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ)) * D
          ≤ (∑ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ)) * max D 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hCoeffSumNonneg
        _ ≤ ((segmentDegree β r : ℝ) + 1) * max D 0 := mul_le_mul_of_nonneg_right hsum (le_max_right _ _)
    linarith
  have hTransfer := TransferCertificate.pathApprox_mono h1 le_rfl hWeightedSumUpper le_rfl
  have h2 := TransferCertificate.smul_compatibility hSqBound (shiftedLevelCount β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact hMulFactorialLeScale) f2 g2 hTransfer
  simp only [NNReal.coe_natCast] at h2
  have hH : Real.log (∏ _α : GridParameters Φ β r, (q : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2, hCardEqProduct]
    have hLogQNonneg : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ M * ((segmentDegree β r : ℝ) + 1))
    linarith
  have h3 := GradedFlag.wittInputs_pushed (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (q := fun _ => q) (q' := fun _ => q')
    hSqBound (some (threePoints i)) (2 * r : ℝ≥0) (by push_cast; exact hConstraint) hσ1 hSpec hH
    (by push_cast; linarith [hWeight]) (by linarith [hGSpec]) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at h3
  have h4 := TransferCertificate.smul_compatibility hSqBound ((shiftedLevelCount β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact hPowLe)
    (by linarith [hWeight]) (by linarith [hGSpec]) h3
  have h5 := TransferCertificate.pathApprox_mono h4 (R' := budget5) (D' := _) (o' := 200 * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR)))
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact averaged_term_le_budget hWeightNonneg10 hr1 hSizePos2 hδ1 hσ1 hSigmaLeScaledS hLogSigmaDivDeltaNonneg hℓ hLogS1Ge hs0 hBudgetLe2)
    le_rfl
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact averaged_error_le hWeightNonneg10 hr1 ho hδ.le)
  exact bounded_approx_of_path_approx h5

theorem exists_filtered_coordinate_bound : ∃ C : ℝ, 0 < C ∧ ∀ {w : ZeroEstimates.Setup2} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {R D o scaleR S₁ deltaR z budget5 : ℝ},
    ParameterSet h η β r k₀ → HasUniformPathApproximation y R D o → 0 ≤ o → TransferCertificate.ApproxRegime scaleR S₁ deltaR → Real.log q ≤ z → 1 ≤ z →
    C * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ →
    shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10 →
    C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ budget5 →
    ∀ i : Fin 3, HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) y)) budget5
      (C * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR))) := by
  refine ⟨200, by norm_num, ?_⟩
  intro w h η β r Φ _ _ q q' _ _ k₀ y R D o scaleR S₁ deltaR z budget5 hN hy ho hRadiusLe7 hz hOneLeZ5 hS _ hBudgetLe2 i
  obtain ⟨X₀, -, -, hXZeroNondegenerate, -⟩ := exists_disjoint_uniform_copy (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hSizePos2 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ hXZeroNondegenerate
    exact AuxiliaryTheory.PrimeCoordinates.ForwardStep.IsRat.radius_nonneg3 hu
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hWeightNonneg10 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hρ : ((shiftedLevelCount β r : ℕ) : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hOneLeRho10 : (1 : ℝ) ≤ shiftedLevelCount β r := by rw [hρ]; linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hRadiusLe7.hBase3])
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) ≤
      Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) := Real.sqrt_le_sqrt (by linarith)
  have hS0 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (segmentDegree β r + 1) ≤ S₁ :=
    budget_mono_weight hOneLeRho10 hsq (Real.sqrt_nonneg _) hL hSizePos2 hWeightNonneg10 hS
  have hScaledRBound : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (segmentDegree β r + 1) ≤ budget5 :=
    budget_mono_weight (ρ := 1) le_rfl hsq (Real.sqrt_nonneg _) hL hSizePos2 hWeightNonneg10 (by linarith [hBudgetLe2])
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · exact filtered_coordinate_of_empty hy ho hRadiusLe7 hScaledRBound _
  · exact filtered_coordinate_of_nonempty hN hy ho hRadiusLe7 hz hOneLeZ5 hS0 hScaledRBound i

end ZetaTheory.SieveParams.LogEstimates2
