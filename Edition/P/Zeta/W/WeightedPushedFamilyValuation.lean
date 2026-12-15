/- Reading edition
Defines row-weighted profiles and node frame sums, then proves the pushed weighted stack
satisfies the full valuation estimate and Witt filtered shifted bounds under size
hypotheses.
-/

module

public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.S.StackedFamilyApproximation
public import P.Zeta.P.PrimeReductionComparison
public import P.Zeta.S.StabilizerProjectionShiftError
public import P.Zeta.D.DisjointSupportSquareBound
public import P.Zeta.P.PushedEvalPairDistanceBound
public import P.Zeta.S.StabilizerProjectionStability
public import P.Zeta.F.FramedNodeSumNormBound
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.Zeta.E.ErrorLevelExponentialForms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate
open ZetaTheory.GradedFlag.StackedFamilyDefinitions ZetaTheory.GradedFlag.ErrorLevelExponentialForms

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

def weightedRowProfile (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : ProfileFamily r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def weightedStackFamily {sc : InfiniteDepthScaling} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (g α)) :
    StructuralData w (∀ α, ZMod (Q α)) :=
  StructuralData.stack fun α => StructuralData.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toRationalApproximantFamily.toStructuralData

def nodeFrameSum (P : Nat.Primes) (n : ℕ) (a : Φ → ProfileFamily r) (E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : IntegralProjectivePoint) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then coneSum Finset.univ fun φ => nodeShellPoint (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

theorem pushed_family_full_valuation {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (g α))
    (hst : ∀ α, IsDecreasingProfile sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hLogBound28 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Full2.HasPrimewiseApproximation sc (sc.τ / sc.T) (pushNodeFamily Q' v ρ₀ (weightedStackFamily ρ₀ J))
      (fun P E => nodeFrameSum P sc.n (weightedRowProfile ρ₀ g) E v) (PrimePowerApproximation.lowDigitSum sc 5) := by
  show Full2.HasPrimewiseApproximation sc (sc.τ / sc.T) (pushNodeFamily Q' v ρ₀ (stackedFamily ρ₀ J))
    (fun P E => framedNodeSum P sc.n (scaledTable ρ₀ g) E v) (PrimePowerApproximation.lowDigitSum sc 5)
  obtain ⟨hLogBound, hSmallE, hEpsT, hB, hHeightAux⟩ := error_levels_exp_form hScaled8
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by rw [hEpsT]; exact (Real.exp_pos _).le
  have hε0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by rw [hSmallE]; exact (Real.exp_pos _).le
  have hFractionSumLe : PrimePowerApproximation.lowDigitSum sc 5 / 2 + PrimePowerApproximation.lowDigitSum sc 5 / 8 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by linarith only [hLowDigitSumNonneg]
  intro X hX
  obtain ⟨indexSetX, hIX⟩ := hX.1
  obtain ⟨A₁, hA₁, hAIndepX⟩ := exists_nondegenerate_indep (∀ α, ZMod (Q α)) hX.1
  obtain ⟨indexSetA, hIndexSetA⟩ := hA₁.1
  have h₁ : Uniform2 (pair2 X A₁) := nondegenerate_pair_iff.2 ⟨hX, hA₁, hAIndepX.symm⟩
  have hI : DependsOn (pair2 X A₁) ((indexSetX ∪ indexSetA : Finset CoordSlot) : Set CoordSlot) :=
    Locality.pair_dependsOn_support hIX hIndexSetA
  obtain ⟨A₂, I₁, hd, hA₂, hUniformCopy⟩ := exists_disjoint_uniform_copy (∀ α, ZMod (Q α)) (indexSetX ∪ indexSetA)
  have hI₁ : DependsOn A₂ (I₁ : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hUniformCopy
  have h₂ : Uniform2 (pair2 X A₂) :=
    nondegenerate_pair_iff.2 ⟨hX, hA₂, indep_of_disjoint_supports hIX hI₁ (Finset.disjoint_union_left.1 hd).1⟩
  have hG := PushedEvalPairDistanceBound.dist_pair_transform_le_of_rare_disagreement hScaled8 v hWitness ρ₀ hρ J hst hg hQ hQ' hLogBound28 hnm X A₁ A₂ h₁ h₂ hd hI hI₁
  have hPa := PrimeReductionComparison.reduce_pushed_eval_close_to_core hScaled8 v hWitness ρ₀ hρ J hst hg hQ hQ' hLogBound28 hnm X A₁ h₁
  have hPairEstimate := DisjointSupportSquareBound.pushed_eval_sq_dist_le_half v ρ₀ (stackedFamily ρ₀ J) X A₁ A₂ h₁ h₂ hd hI hI₁
  have hFixX := (pushNodeFamily Q' v ρ₀ (stackedFamily ρ₀ J)).fix X hX
  generalize (pushNodeFamily Q' v ρ₀ (stackedFamily ρ₀ J)).Y X = z at hPairEstimate hFixX ⊢
  generalize pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A₁) = y₁ at hPairEstimate hG hPa
  generalize pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A₂) = y₂ at hPairEstimate hG
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hG hPa) hFractionSumLe ?_
  rintro P hPIn ⟨hG2, of_determined2⟩ E hE hDetermined
  beta_reduce
  have hGE := hG2 E hE hDetermined
  have hpa := of_determined2 E hE hDetermined
  have hpr := StabilizerProjectionShiftError.stabilizer_proj_shift_dist_le (w := w) hScaled8 v hWitness ρ₀ hρ hst hg hQ' hnm X A₁ h₁ P hPIn E hE hDetermined
  obtain ⟨hTowerBound, hPrimePowLe, hip⟩ :=
    FramedNodeSumNormBound.framedNodeSum_norm_le (w := w) hScaled8 v hWitness ρ₀ hρ hst hg hQ' hLogBound28 hnm X A₁ h₁ P hPIn E hE hDetermined
  clear hG2 of_determined2 hG hPa
  generalize framedNodeSum (w := w) P sc.n (scaledTable ρ₀ g) E v = t at hpa hpr hTowerBound hip ⊢
  generalize prefixLiftSum (w := w) P ρ₀ A₁ = shift12 at hGE hpa hpr hPrimePowLe hip
  have hShiftPreservesNorm : ∀ u, norm2 ((w.core P).shiftIncrement u) = norm2 u := fun u => by
    show dist _ 0 = dist _ 0
    rw [← (w.core P).pushforward_zero, (w.core P).isometry_pushforward.dist_eq]
  have hm0 : 0 ≤ norm2 shift12 := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have hShiftNormNonneg : 0 ≤ norm2 ((w.core P).shiftIncrement t) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have hFixedBySt : Invariant2 X (w.A.restrictValue P z) := fun g hg => by rw [← reduce_smul_action, hFixX g hg]
  have hp : dist (stabilizerProj X ((w.core P).shiftIncrement (t ⊞₂ shift12))) ((w.core P).shiftIncrement t) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
    rw [← shiftIncrement_stabilizerProj (w.core P) hX.1]
    exact hpr
  have hyz : dist y₁ z ≤ norm2 shift12 + 3 * PrimePowerApproximation.lowDigitSum sc 3 :=
    le_of_sq_le_half_sq dist_nonneg dist_nonneg hm0 hε0 hGE hPairEstimate
  have hx : dist ((w.core P).shiftIncrement (t ⊞₂ shift12)) (w.A.restrictValue P z) ≤ norm2 shift12 + 4 * PrimePowerApproximation.lowDigitSum sc 3 := by
    have h1 := dist_triangle ((w.core P).shiftIncrement (t ⊞₂ shift12)) (w.A.restrictValue P y₁) (w.A.restrictValue P z)
    have h2 : dist ((w.core P).shiftIncrement (t ⊞₂ shift12)) (w.A.restrictValue P y₁) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
      rw [dist_comm]
      exact hpa
    have h3 := (lipschitz_reduce P y₁ z).trans hyz
    linarith only [h1, h2, h3]
  have hxn : norm2 ((w.core P).shiftIncrement t) ^ 2 + norm2 shift12 ^ 2 - 2 * PrimePowerApproximation.lowDigitSum sc 3 * norm2 shift12 ≤
      norm2 ((w.core P).shiftIncrement (t ⊞₂ shift12)) ^ 2 := by
    rw [hShiftPreservesNorm, hShiftPreservesNorm, normOf_box_sq]
    linarith only [hip]
  have hHeightEstimate := StabilizerProjectionStability.fixed_point_sq_dist_le hFixedBySt hε0 hHeightAux hm0 hp hx hxn
  have hPrimePowEstimate := error_product_le_sq hLogBound hSmallE hEpsT hm0 hShiftNormNonneg (hB ▸ hPrimePowLe) (by rw [hShiftPreservesNorm, ← hB]; exact hTowerBound)
  exact le_of_sq_le_sq_of_nonneg dist_nonneg hLowDigitSumNonneg (hHeightEstimate.trans hPrimePowEstimate)

theorem pushed_family_witt_filtered {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ c : ℝ≥0) (hρ : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (g α))
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hLogBound28 : ∀ α, Real.log (Q α) + Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    HasUniformBoundedApproximation (StructuralData.smul c (pushNodeFamily Q' v ρ₀ (weightedStackFamily ρ₀ J))) (sc.G ^ 2) (PrimePowerApproximation.lowDigitSum sc 5) := by
  have hTPowLower : (10 : ℝ) ^ 5000 ≤ sc.T := hScaled8.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTPowLower
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with hAEq6
  have ha0 : 0 < a := Real.rpow_pos_of_pos hTPos _
  have hAPowEqT : a ^ 1000 = sc.T := by
    rw [hAEq6, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [hAEq6, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hTenPowLeA : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [hAPowEqT, ← pow_mul] at h
    exact absurd hTPowLower (not_le.2 h)
  have hOneLeA : 1 ≤ a := le_trans (by norm_num) hTenPowLeA
  have hAPowLeG : a ^ 1000 ≤ sc.G := by rw [hAPowEqT]; exact sc.threshold_le_half
  have hc0 : (0 : ℝ) ≤ c := c.2
  have hRhoZeroNonneg : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hRAddRhoLeA : (r : ℝ) + ρ₀ ≤ a := by linarith
  obtain ⟨hRStep, hSumBound⟩ := radius_degree_budget (K := (r : ℝ) + ρ₀) hTenPowLeA hAPowLeG (by positivity) hr0 (by linarith) hRAddRhoLeA
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have hOneLeG : 1 ≤ sc.G := le_trans (one_le_pow₀ hOneLeA) hAPowLeG
  have hTenPowLeATenth : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) hTenPowLeA 10
  have hATenthLeS : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left hOneLeG (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans hTenPowLeATenth hATenthLeS)
  have hOneLeS : 1 ≤ S₁ := le_trans (by norm_num) hS1
  obtain ⟨ω, hω⟩ := exists_weighting_large_level ((S₁ ^ 9) ^ 140)
  have hScaleConditions : ApproxRegime (S₁ ^ 9) S₁ (a ^ 10)⁻¹ :=
    { hHundredLe7 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ hOneLeS (by norm_num)))
      hBase3 := hS1
      hScaleLe10 := le_self_pow₀ hOneLeS (by norm_num)
      hPowMulLe2 := pow_le_pow_right₀ hOneLeS (by norm_num)
      lo_le2 := by
        rw [one_div]
        exact inv_anti₀ (by positivity) hATenthLeS
      hInvLeOne := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeA)
      output := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    have hle : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), Real.log (Q α) ≤ a := by
      intro α _
      have h1 := hLogBound28 α
      have h2 : 0 ≤ Real.log (Q' α : ℝ) := Real.log_natCast_nonneg _
      linarith
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum hle
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have hZeroEstimate := ZetaTheory.GradedFlag.StackedFamilyApproximation.stacked_family_rat_approx hScaled8 ρ₀ hRAddRhoLeA J hnm
  rw [hb] at hZeroEstimate
  have hApproximation : TransferCertificate.HasUniformPathApproximation (weightedStackFamily ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := hZeroEstimate
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ hOneLeA (by norm_num)) hATenthLeS
  have hStepEstimate := wittInputs_pushed (q' := Q') hScaleConditions v ρ₀ (by linarith) hOneLeA haS hH hRStep hSumBound hApproximation
  have hca : (c : ℝ) ≤ a := by linarith
  have hS0 : 0 ≤ S₁ := le_trans zero_le_one hOneLeS
  have hε0 : 0 < (a ^ 10)⁻¹ := inv_pos.2 (by positivity)
  have hInvTLeInvAPow : 1 / sc.T ≤ (a ^ 10)⁻¹ := by
    rw [← hAPowEqT, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeA (by norm_num))
  have hRhoExprLeFourA : 2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3 ≤ 4 * a := by linarith
  have ho' : 1 / sc.T + (2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3) * (a ^ 10)⁻¹ ≤ 5 * a * (a ^ 10)⁻¹ := by
    have h1 : (a ^ 10)⁻¹ ≤ a * (a ^ 10)⁻¹ := le_mul_of_one_le_left hε0.le hOneLeA
    have h2 := mul_le_mul_of_nonneg_right hRhoExprLeFourA hε0.le
    linarith
  have hInvAPowLeLowDigitSum : (a ^ 5)⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← hAPowEqT, ← Real.rpow_natCast a 1000, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast a 5,
      ← Real.rpow_neg ha0.le]
    apply Real.rpow_le_rpow_of_exponent_le hOneLeA
    norm_num
  have h5 : 5 * a ^ 2 * (a ^ 10)⁻¹ ≤ (a ^ 5)⁻¹ := by
    have e : 5 * a ^ 2 * (a ^ 10)⁻¹ = (5 / a ^ 3) * (a ^ 5)⁻¹ := by
      field_simp
    rw [e]
    have hFiveLeACube : 5 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ hOneLeA (by norm_num))
    have hq : 5 / a ^ 3 ≤ 1 := (div_le_one (by positivity)).2 hFiveLeACube
    exact mul_le_of_le_one_left (inv_nonneg.2 (by positivity)) hq
  have hTwoAPowLeG : 2 * a ^ 11 ≤ sc.G := by
    have e : a ^ 1000 = a ^ 11 * a ^ 989 := by ring
    have h2 : 2 ≤ a ^ 989 := le_trans (by linarith) (le_self_pow₀ hOneLeA (by norm_num))
    have h3 : 0 ≤ a ^ 11 := by positivity
    nlinarith
  intro X hX
  obtain ⟨y, hy, hYSpec⟩ := hStepEstimate X hX
  refine ⟨c • y, (hy.range.smul c).mono ?_, ?_⟩
  · calc (c : ℝ) * _ ≤ (c : ℝ) * S₁ := mul_le_mul_of_nonneg_left hRStep hc0
      _ ≤ a * S₁ := mul_le_mul_of_nonneg_right hca hS0
      _ = (2 * a ^ 11) * sc.G := by rw [hS₁]; ring
      _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right hTwoAPowLeG (le_trans zero_le_one hOneLeG)
      _ = sc.G ^ 2 := by ring
  · show dist (c • y) (c • (pushNodeFamily Q' v ρ₀ (weightedStackFamily ρ₀ J)).Y X) ≤ PrimePowerApproximation.lowDigitSum sc 5
    rw [MetricCone.dist_smul_smul]
    calc (c : ℝ) * dist y _ ≤ a * (5 * a * (a ^ 10)⁻¹) :=
          mul_le_mul hca (hYSpec.trans ho') dist_nonneg ha0.le
      _ = 5 * a ^ 2 * (a ^ 10)⁻¹ := by ring
      _ ≤ (a ^ 5)⁻¹ := h5
      _ ≤ PrimePowerApproximation.lowDigitSum sc 5 := hInvAPowLeLowDigitSum

end ZetaTheory.GradedFlag
