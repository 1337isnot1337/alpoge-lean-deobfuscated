/- Reading edition
Provides elementary rpow inequalities and stacked reduction bounds, then shows split node
families are approximated by single weight node families within twenty times the sixth
error level.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.W.WeightedStackAsymptoticMonotone
public import P.Zeta.P.PushedComparisonTransfer
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.F.FilteredShiftedRadiusMonotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.Full2.SplitNodeComparison

theorem le_rpow_one_div_of_pow_le2 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem sqrt_mul_sq_le {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) : Real.sqrt (n * D ^ 2) ≤ n * D := by
  have h0 : 0 ≤ n * D ^ 2 * (n - 1) := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg D)) (by linarith)
  calc Real.sqrt (n * D ^ 2) ≤ Real.sqrt ((n * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n * D := Real.sqrt_sq (mul_nonneg (by linarith) hD)

theorem poly_mul_rpow_le_243 {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hx : r + 100 ≤ T ^ (1 / 1000 : ℝ)) :
    18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ T ^ (-(1 / 243 : ℝ)) := by
  have hTPos4 : 0 < T := by linarith
  have hx3 : (T ^ (1 / 1000 : ℝ)) ^ 3 = T ^ (3 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hle : 18 * (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 := by
    have h1 : (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 18 * (r + 1) ^ 2 ≤ T ^ (1 / 1000 : ℝ) * (T ^ (1 / 1000 : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ = (T ^ (1 / 1000 : ℝ)) ^ 3 := by ring
  calc 18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 * T ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hTPos4.le _)
    _ = T ^ ((3 / 1000 : ℝ) + -(1 / 3 : ℝ)) := by rw [hx3, ← Real.rpow_add hTPos4]
    _ ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem combined_error_le_twenty_mul_neg_rpow {T β ϖ : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hβ : T ≤ β) (hϖ : 2 / 5 * β ≤ ϖ) :
    3 * (4 * (2 * T ^ (-(1 / 243 : ℝ))) + 20 * T ^ (-(1 / 243 : ℝ)) + 100 / ϖ) ≤ 20 * T ^ (-(1 / 729 : ℝ)) := by
  have hTPos4 : 0 < T := by linarith
  have h5 : 0 ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  have hTPowNonneg : 0 ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  have h1 : 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (-(1 / 729 : ℝ)) := by
    calc 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 243 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = T ^ ((1 / 1000 : ℝ) + -(1 / 243 : ℝ)) := (Real.rpow_add hTPos4 _ _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hVarpiPos : 0 < ϖ := by linarith
  have h2 : 3 * (100 / ϖ) ≤ 750 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ hVarpiPos hTPos4]
    linarith
  have h3 : 750 / T ≤ T ^ (-(1 / 729 : ℝ)) := by
    have hxx : T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_add hTPos4]
      norm_num
    calc 750 / T ≤ T ^ (2 / 1000 : ℝ) / T := by
          rw [div_le_div_iff_of_pos_right hTPos4, ← hxx]
          nlinarith
      _ = T ^ ((2 / 1000 : ℝ) - 1) := (Real.rpow_sub_one hTPos4.ne' _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  generalize 100 / ϖ = A at h2 ⊢
  generalize 750 / T = B at h2 h3
  linarith

end ZetaTheory.Full2.SplitNodeComparison

namespace ZetaTheory.Full2.WeightedStackMonotone
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

set_option maxHeartbeats 800000 in
theorem le_stack_reduction_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {r : ℕ}
    (hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q Q' q q' : ℕ} [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q']
    (hqPrimeLeQPrime : (q' : ℝ) * sc.T ^ 10 ≤ Q') (hQLarge : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hQPrimeSmall : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (hLogQSum : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hab : ∀ α m μ, g' α m μ ≤ a m μ)
    (hAdmissible66 : ∀ α, w.VanishingWeights sc Q (g' α)) (J : w.VanishingWeights sc q a) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le liftAdd (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => Q') v 0 (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 hAdmissible66))
      (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') v 0 (GradedFlag.weightedStackFamily (Q := fun _ => q) 0 fun _ => J))
      (2 * PrimePowerApproximation.lowDigitSum sc 5) := by
  classical
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have hLogQNonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hLogQPrimeNonneg : 0 ≤ Real.log (Q' : ℝ) := Real.log_natCast_nonneg Q'
  have hPowFourLeTen : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hQq : (q : ℝ) * sc.T ^ 4 ≤ Q := le_trans (mul_le_mul_of_nonneg_left hPowFourLeTen (Nat.cast_nonneg _)) hQLarge
  have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hxx : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) :=
          (Real.rpow_add hTPos4 _ _).symm
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hLowOneNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := Real.rpow_nonneg hTPos4.le _
  have he1 : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [PrimePowerApproximation.lowDigitSum]; norm_num
  have hLowDigit2 : PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [PrimePowerApproximation.lowDigitSum]; norm_num
  have hc : ∀ α : Unit × Fin (r + 1), ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0 : ℝ≥0) : ℝ) ≤ r := fun α => by
    simp only [add_zero, NNReal.coe_natCast]
    exact_mod_cast Nat.sub_le _ _
  have h1 : ∀ α : Unit × Fin (r + 1), Le (PrimePowerApproximation.addLiftedResidue Q q)
      (StructuralData.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) (hAdmissible66 α).toRationalApproximantFamily.toStructuralData)
      (StructuralData.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) J.toRationalApproximantFamily.toStructuralData) (r * PrimePowerApproximation.lowDigitSum sc 1) := fun α =>
    TransferCertificate.le_mono_error2 (TransferCertificate.le_smul (PrimePowerApproximation.le_of_pointwise_le (hab α) (hAdmissible66 α) J hQq hT hLogUpperQLeTRoot) _)
      (mul_le_mul_of_nonneg_right (hc α) hLowOneNonneg)
  have hpi : Le liftAdd (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 hAdmissible66) (GradedFlag.weightedStackFamily (Q := fun _ => q) 0 fun _ => J)
      (Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1) ^ 2)) := TransferCertificate.le_stack h1
  have hsq : Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1) ^ 2) ≤ (r + 1) * (r * PrimePowerApproximation.lowDigitSum sc 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact SplitNodeComparison.sqrt_mul_sq_le (by linarith) (mul_nonneg hr0 hLowOneNonneg)
  have hApplied := asympMonotone_weightedStack hT (Φ := Unit) (r := r) 0 hnm (Q := fun _ => Q) (fun _ => hLogUpperQLeTRoot) hAdmissible66
    (S := (r + 1) * Real.log Q) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard])
  have hS : Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤ (r + 1) * Real.log Q := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
  have hLogProdLe : Real.log (∏ _α : Unit × Fin (r + 1), (Q' : ℝ)) + Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Real.log_pow, Real.log_pow, hcard]
    have h2 : ((r : ℝ) + 1) * (Real.log Q + Real.log Q') ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) hLogQSum (by linarith) (Real.rpow_nonneg hTPos4.le _)
    have h3 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hTPos4]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    linarith
  have hq : ∀ _α _β : Unit × Fin (r + 1), (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := fun _ _ => by
    have h0 : (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) := by positivity
    calc (3 : ℝ) ^ r * (r + 1) * q' * sc.T ^ 4 = ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 4 := by ring
      _ ≤ ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 10 := mul_le_mul_of_nonneg_left hPowFourLeTen h0
      _ ≤ q := hQPrimeSmall
  have hTransfer := GradedFlag.pushed_le_of_le (Q := fun _ => Q) (q := fun _ => q) (Q' := fun _ => Q') (q' := fun _ => q')
    hT v hWitness 0 (by simp only [NNReal.coe_zero, add_zero]; linarith) _ _ (TransferCertificate.le_mono_error2 hpi hsq) hApplied hS
    (fun _ => le_trans (mul_le_mul_of_nonneg_left hPowFourLeTen (Nat.cast_nonneg _)) hqPrimeLeQPrime) hq hLogProdLe hnm
  refine TransferCertificate.le_mono_error2 hTransfer ?_
  have hRLogQLe : ((r : ℝ) + 1) * Real.log Q ≤ sc.T := by
    have : ((r : ℝ) + 1) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) hLogUpperQLeTRoot hLogQNonneg (Real.rpow_nonneg hTPos4.le _)
    linarith
  have hk : hKBound6 (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 2 * PrimePowerApproximation.lowDigitSum sc 1 := by
    rw [he1]
    unfold hKBound6
    have ha : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_mul hTPos4.le]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    have hb : sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      calc sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-3 : ℝ) * sc.T :=
            mul_le_mul_of_nonneg_left hRLogQLe (Real.rpow_nonneg hTPos4.le _)
        _ = sc.T ^ ((-3 : ℝ) + 1) := by rw [Real.rpow_add hTPos4, Real.rpow_one]
        _ ≤ sc.T ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    have hSqEq : (2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2 = 4 * sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hTPos4.le]
      norm_num
    have h2n : 0 ≤ 2 * sc.T ^ (-(1 / 3 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg hTPos4.le _)
    calc Real.sqrt (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q))
        ≤ Real.sqrt ((2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2) := Real.sqrt_le_sqrt (by rw [hSqEq]; linarith)
      _ = 2 * sc.T ^ (-(1 / 3 : ℝ)) := Real.sqrt_sq h2n
  have hSqrtCardLe : Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ r + 1 := by
    rw [hcard]
    calc Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r + 1 := Real.sqrt_sq (by linarith)
  have a3 := SplitNodeComparison.poly_mul_rpow_le_243 hOneLeT5 hr0 hx
  rw [← he1, ← hLowDigit2] at a3
  simp only [NNReal.coe_zero, add_zero]
  have a1 : (r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤
      r * PrimePowerApproximation.lowDigitSum sc 1 * (r + 1) := mul_le_mul_of_nonneg_left hSqrtCardLe (mul_nonneg hr0 hLowOneNonneg)
  have a2 : 8 * (r : ℝ) * hKBound6 (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 8 * r * (2 * PrimePowerApproximation.lowDigitSum sc 1) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hr0 hr0) hLowOneNonneg, mul_nonneg hr0 hLowOneNonneg]

end ZetaTheory.Full2.WeightedStackMonotone

namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

set_option maxHeartbeats 800000 in
theorem exists_split_node_approx : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q Q' q q' : ℕ) [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q'], (q' : ℝ) * sc.T ^ 10 ≤ Q' → (q : ℝ) * sc.T ^ 10 ≤ Q →
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.VanishingWeights sc Q (suffixGridProfile g f r k α)) (family8 : ∀ α, w.VanishingWeights sc Q (prefixGridProfile g f r m α))
      (J : w.VanishingWeights sc q (bandIndicatorProfile2 g f)),
      Le liftAdd (splitNodeFamily r k m J₁ family8 Q' ϖ R) (singleWeightNodeFamily r 0 J q' ϖ R) (20 * PrimePowerApproximation.lowDigitSum sc 6) := by
  refine ⟨2000, ?_⟩
  intro w sc g hBalance hWidth2 hT hTheta6 Θ r m k hrPos2 hrBound hrLe hrAux hΘ hThetaPow hmPos3 hkPos3 hScale13 ϖ i₀ hi0 hϖ f _hf hfBound R hR
    compare_prime_scales Q Q' q q' _ _ _ _ hqPrimeLeQPrime hQLarge hQQ2 hQPrimeSmall hLogQSum hLogQLe12 hτ J₁ family8 J
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hThetaSqLe : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := SplitNodeComparison.le_rpow_one_div_of_pow_le2 (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 2) hTPos4.le (N := 1000) (by norm_num)
      (by rw [← pow_mul]; exact hThetaPow)
    simpa using h
  have hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  obtain ⟨-, hW⟩ := hBalance
  unfold GridParameters at hW
  obtain ⟨-, -, hTPowLeBeta, -⟩ := hW
  have hβ : sc.T ≤ g.β := le_trans (le_self_pow₀ hOneLeT5 (by norm_num)) hTPowLeBeta
  have hVarpiPos : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.etaPos.le)
    nlinarith [g.betaPos]
  have hVarpiPos4 : (0 : ℝ) < ϖ := by linarith [g.betaPos]
  have hVarpiPosNN : (0 : ℝ≥0) < ϖ := NNReal.coe_pos.1 hVarpiPos4
  have hGSqLe : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := (le_div_iff₀ hVarpiPos4).2 (by linarith)
  have hqLeQ2 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT5)) hqPrimeLeQPrime
  have hTauQPrime : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := le_trans hτ (mul_le_mul_of_nonneg_left hqLeQ2 sc.tauPos.le)
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by simp; linarith
  have hWeightLeFour : ∀ v : IntegralProjectivePoint, ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [nodeWeight]
  have h0 : ∀ v : IntegralProjectivePoint, rootNodeWeight 0 v = 0 := fun v => by cases v <;> simp [rootNodeWeight]
  have hLowDigit2 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTPos4.le _
  have hE : ∀ v : IntegralProjectivePoint, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
      (∀ α m μ, g' α m μ ≤ bandIndicatorProfile2 g f m μ) → ∀ hAdmissible66 : ∀ α, w.VanishingWeights sc Q (g' α),
      Le liftAdd (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => Q') v 0 (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 hAdmissible66)))
        (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') v (rootNodeWeight 0 v)
          (GradedFlag.weightedStackFamily (Q := fun _ => q) (rootNodeWeight 0 v) fun _ => J))) (4 * (2 * PrimePowerApproximation.lowDigitSum sc 5)) := by
    intro v hWitness g' hab hAdmissible66
    rw [h0 v]
    refine TransferCertificate.le_mono_error2 (TransferCertificate.le_smul (WeightedStackMonotone.le_stack_reduction_bound hT hx hqPrimeLeQPrime hQLarge hQPrimeSmall hLogQSum hab hAdmissible66 J v hWitness) _) ?_
    exact mul_le_mul_of_nonneg_right (hWeightLeFour v) (by linarith)
  have hIs : ∀ v : IntegralProjectivePoint, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
      (hAdmissible66 : ∀ α, w.VanishingWeights sc Q (g' α)),
      TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => Q') v 0 (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 hAdmissible66)))
        ((R : ℝ) / (ϖ : ℝ)) (PrimePowerApproximation.lowDigitSum sc 5) := by
    intro v hWitness g' hAdmissible66
    refine SieveParams.FilteredShiftedMono.filteredShifted_mono_radius (GradedFlag.pushed_family_witt_filtered (Q' := fun _ => Q') hT v hWitness 0 (nodeWeight v) ?_ hAdmissible66 (fun _ => hTauQPrime)
      (fun _ => hLogQSum) hnm) hGSqLe
    have := hWeightLeFour v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have hBoundedOption : ∀ v : IntegralProjectivePoint, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') v (rootNodeWeight 0 v)
          (GradedFlag.weightedStackFamily (Q := fun _ => q) (rootNodeWeight 0 v) fun _ => J))) ((R : ℝ) / (ϖ : ℝ)) (PrimePowerApproximation.lowDigitSum sc 5) := by
    intro v hWitness
    rw [h0 v]
    refine SieveParams.FilteredShiftedMono.filteredShifted_mono_radius (GradedFlag.pushed_family_witt_filtered (Q' := fun _ => q') hT v hWitness 0 (nodeWeight v) ?_ (fun _ => J)
      (fun _ => hτ) (fun _ => hLogQLe12) hnm) hGSqLe
    have := hWeightLeFour v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have hKTermLe : ∀ α m' μ, suffixGridProfile g f r k α m' μ ≤ bandIndicatorProfile2 g f m' μ := fun α m' μ => by
    unfold suffixGridProfile; split_ifs <;> simp
  have hMTermLe : ∀ α m' μ, prefixGridProfile g f r m α m' μ ≤ bandIndicatorProfile2 g f m' μ := fun α m' μ => by
    unfold prefixGridProfile; split_ifs <;> simp
  have hAbsLeTwo : ∀ u : ℤ, (some (-2) : IntegralProjectivePoint) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hm1 : ∀ u : ℤ, (some (-1) : IntegralProjectivePoint) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hinf : ∀ u : ℤ, (none : IntegralProjectivePoint) = some u → |u| ≤ 2 := fun u hu => by simp at hu
  have hCert : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  unfold splitNodeFamily singleWeightNodeFamily combineNodes
  refine TransferCertificate.le_mono_error2 (TransferCertificate.le_smul (TransferCertificate.saturated_le_of_le three_injective hCert (by norm_num) hVarpiPosNN (δ := 4 * (2 * PrimePowerApproximation.lowDigitSum sc 5))
    (o := PrimePowerApproximation.lowDigitSum sc 5) ?_ ?_ ?_) 3) ?_
  · intro i
    fin_cases i
    · exact hE none hinf hMTermLe family8
    · exact hE (some (-2)) hAbsLeTwo hKTermLe J₁
    · exact hE (some (-1)) hm1 hKTermLe J₁
  · intro i
    fin_cases i
    · exact hIs none hinf family8
    · exact hIs (some (-2)) hAbsLeTwo J₁
    · exact hIs (some (-1)) hm1 J₁
  · intro i
    fin_cases i
    · exact hBoundedOption none hinf
    · exact hBoundedOption (some (-2)) hAbsLeTwo
    · exact hBoundedOption (some (-1)) hm1
  · have hF := SplitNodeComparison.combined_error_le_twenty_mul_neg_rpow hOneLeT5 (by linarith) hβ hVarpiPos
    have hLowFiveEq : PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [PrimePowerApproximation.lowDigitSum]; norm_num
    have hLowSixEq : PrimePowerApproximation.lowDigitSum sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [PrimePowerApproximation.lowDigitSum]; norm_num
    rw [← hLowFiveEq, ← hLowSixEq] at hF
    push_cast
    linarith

end ZetaTheory.Full2
