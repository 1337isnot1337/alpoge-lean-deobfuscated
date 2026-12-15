/- Reading edition
Verifies the numeric budget 1/T + 20L2g ≤ L3²/4. Combines norm and Gram estimates to bound
the squared distance between a restricted family and stacked approximants in terms of
energies.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.R.RestrictionDomination
public import P.Zeta.A.ApproximationFromDomination
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.N.NormAndRestrictionBasics
public import P.Zeta.N.NormBoundsForRestrictedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.WideExpansionSupport

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

theorem error_budget_le_level_three_sq {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) {scaledRoot : ℝ} (hOneLeLevel : 1 ≤ scaledRoot) (hNormLe19 : scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + 20 * lowDigitSum sc 2 * scaledRoot ≤ thirdOrderTolerance sc ^ 2 / 4 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have e2 : lowDigitSum sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold lowDigitSum; norm_num
  have hSqEq : thirdOrderTolerance sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold thirdOrderTolerance lowDigitSum
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  set a : ℝ := -(1 / 9 : ℝ) + 1 / 1000 with ha
  have hinv : 1 / sc.T ≤ sc.T ^ a := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num [ha])
  have hmul : lowDigitSum sc 2 * scaledRoot ≤ sc.T ^ a := by
    rw [e2, ha, Real.rpow_add hTPos4]
    exact mul_le_mul_of_nonneg_left hNormLe19 (by positivity)
  have hTRootGe : (84 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    have h5 : (84 : ℝ) ^ (30 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (60 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 30 : ℝ) ≤ sc.T ^ (-(2 / 27 : ℝ) - a) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num [ha])
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) := by
    rw [← Real.rpow_add hTPos4]; ring_nf
  have hTPowNonneg : 0 ≤ sc.T ^ a := by positivity
  rw [hSqEq, hsplit]
  have hk := mul_le_mul_of_nonneg_left (hTRootGe.trans hb) hTPowNonneg
  calc 1 / sc.T + 20 * lowDigitSum sc 2 * scaledRoot = 1 / sc.T + 20 * (lowDigitSum sc 2 * scaledRoot) := by ring
    _ ≤ sc.T ^ a + 20 * sc.T ^ a := add_le_add hinv (mul_le_mul_of_nonneg_left                  hmul (by norm_num))
    _ = sc.T ^ a * 84 / 4 := by ring
    _ ≤ sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) / 4 := div_le_div_of_nonneg_right                 hk (by norm_num)

end ZetaTheory.PrimePowerApproximation.WideExpansionSupport

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem restrict_dist_sq_bound (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {scaledRoot : ℝ} (hOneLeLevel : 1 ≤ scaledRoot)
    (hNormLe19 : scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)] {p p' : σ → ℕ → ℝ → ℝ≥0} {lo U δ δ' S Λ e₀ : ℝ}
    (hgp : ∀ α, crossEnergy sc.n (p α) (p α) ≤ scaledRoot ^ 2) (hFamilyBound3 : ∀ α, crossEnergy sc.n (p' α) (p' α) ≤ scaledRoot ^ 2)
    (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hLogQAddLeU : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (hQPrimeLe3 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (hDTpowLeQ : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T)
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (p' α)))
    (v : StructuralData w (∀ α, ZMod (q α))) (hWitness : UniformStackApproximation sc p v lo U δ)
    (hNormYLe3 : ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → norm2 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {models : ∀ α, CellStableFamily w sc (D α) (p' α)} (hvBound3 : ∀ α, CellApproximationBounds (models α))
    (hle : Le liftAdd v (StructuralData.stack fun α => (models α).toStructuralData) (δ' * √(Fintype.card σ))) (hLiftComparison : AsympMonotone v S Λ e₀)
    {gradedFamilies2 : ∀ α, CellStableFamily w sc (q' α) (p α)} (hFamilyCondition5 : ∀ α, CellApproximationBounds (gradedFamilies2 α)) :
    UniformStackApproximation sc p (restrict2 1 q' v) lo (U - 10 * Real.log sc.T) (δ + thirdOrderTolerance sc) ∧
      ∀ X : SampleDomain → ∀ α, ZMod (q' α), Uniform2 X →
        dist ((restrict2 1 q' v).Y X) ((StructuralData.stack fun α => (gradedFamilies2 α).toStructuralData).Y X) ^ 2 ≤
          (√(∑ α, crossEnergy sc.n (p' α) (p' α)) +
              ((δ' + thirdOrderTolerance sc) * √(Fintype.card σ) + e₀ +
                Λ * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) ^ 2 -
            ∑ α, crossEnergy sc.n (p α) (p α) + 20 * (δ + thirdOrderTolerance sc) * Fintype.card σ * scaledRoot := by
  classical
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hLogNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT5
  have hQScaled : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h1 := hQPrimeLe3 α
    have h2 := hDTpowLeQ α
    have h3 : (D α : ℝ) ≤ D α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) hT4Ge
    linarith
  have hBoundAll : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) := fun Q _ h1 h2 α => (hex Q h1 h2 α).1
  have hA1 : UniformStackApproximation sc p (restrict2 1 q' v) lo (U - 10 * Real.log sc.T) (δ + lowDigitSum sc 2) :=
    dominates_restrict hT hσ hU hQScaled hLogQAddLeU v hBoundAll hWitness
  have hLowDigitSumLe2 : lowDigitSum sc 2 ≤ thirdOrderTolerance sc := by
    unfold thirdOrderTolerance lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hA2 : UniformStackApproximation sc p (restrict2 1 q' v) lo (U - 10 * Real.log sc.T) (δ + thirdOrderTolerance sc) := by
    intro Q' _ h1 h2 J
    exact le_mono_error2 (hA1 Q' h1 h2 J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨hA2, fun X hX => ?_⟩
  have hn := WideExpansionSupport.norm_restrict_le_sqrt_energy hT hσ hOneLeLevel hNormLe19 hFamilyBound3 hQPrimeLe3 hDTpowLeQ v hNormYLe3 hvBound3 hle hLiftComparison hX
  have hNormBound : ∀ X : SampleDomain → ∀ α, ZMod (q' α), Uniform2 X → norm2 ((restrict2 1 q' v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) :=
    fun X hX => WideExpansionSupport.norm_restrict_le v hNormYLe3 hX
  have hQLarge : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have h1 := hQScaled α
    have h2 := hQ α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) hT4Ge
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    nlinarith
  have hLogQLe : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    have := (hQl α).2
    linarith
  have hLogQRange : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have hChi : ∀ α, w.VanishingWeights sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ hLogQRange α).1
  have hip := gram_lower_bound_of_dominates hT hσ hOneLeLevel hNormLe19 hgp hgp (restrict2 1 q' v) hA1 hNormBound hQLarge hQl hLogQLe hChi hChi hFamilyCondition5 hX
  have hXs := (nondegenerate_family_iff (E := fun α o => X o α)).1 hX
  have mZ : ∀ α, (gradedFamilies2 α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun o => X o α) :=
    fun α => ⟨(gradedFamilies2 α).toStructuralData.fix _ (hXs.1 α), (gradedFamilies2 α).toStructuralData.mean _ (hXs.1 α)⟩
  have hZ2 : norm2 ((StructuralData.stack fun α => (gradedFamilies2 α).toStructuralData).Y X) ^ 2 = ∑ α, norm2 ((gradedFamilies2 α).Y fun o => X o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact IndependentSums.gram_boxSum_of_indep hXs.2 mZ mZ
  have hNormSq : ∀ α, norm2 ((gradedFamilies2 α).Y fun o => X o α) ^ 2 ≤ crossEnergy sc.n (p α) (p α) + 1 / sc.T := fun α => by
    have h := (hFamilyCondition5 α).norm_sq_eq_weighted_step_sum _ (hXs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  have hTotalSq : norm2 ((StructuralData.stack fun α => (gradedFamilies2 α).toStructuralData).Y X) ^ 2 ≤
      ∑ α, crossEnergy sc.n (p α) (p α) + Fintype.card σ * (1 / sc.T) := by
    rw [hZ2]
    refine (Finset.sum_le_sum fun α _ => hNormSq α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBound := WideExpansionSupport.error_budget_le_level_three_sq hT hOneLeLevel hNormLe19
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hsq : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt hCardSigmaNonneg
  have h5 : Fintype.card σ * (1 / sc.T) + 20 * lowDigitSum sc 2 * scaledRoot * Fintype.card σ ≤
      thirdOrderTolerance sc ^ 2 / 4 * Fintype.card σ := by
    have := mul_le_mul_of_nonneg_right hBound hCardSigmaNonneg
    linarith
  have hd := MetricCone.dist_sq_eq_norm_sq_sub_inner ((restrict2 1 q' v).Y X) ((StructuralData.stack fun α => (gradedFamilies2 α).toStructuralData).Y X)
  have ha0 := normOf_nonneg ((restrict2 1 q' v).Y X)
  set a := norm2 ((restrict2 1 q' v).Y X) with ha
  set A' := √(∑ α, crossEnergy sc.n (p' α) (p' α)) with hA'
  set d₀ := (δ' + thirdOrderTolerance sc / 2) * √(Fintype.card σ : ℝ) + e₀ +
    Λ * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S with hd₀
  set s := thirdOrderTolerance sc / 2 * √(Fintype.card σ : ℝ) with hs
  have hc0 : 0 ≤ thirdOrderTolerance sc := by unfold thirdOrderTolerance lowDigitSum; positivity
  have hs0 : 0 ≤ s := by positivity
  have h2 : a ^ 2 ≤ (A' + d₀) ^ 2 := pow_le_pow_left₀ ha0 hn 2
  have hSumNonneg : 0 ≤ A' + d₀ := ha0.trans hn
  have hSqAdd : (A' + d₀) ^ 2 + s ^ 2 ≤ (A' + (d₀ + s)) ^ 2 := by nlinarith [mul_nonneg hSumNonneg hs0]
  have h7 : s ^ 2 = thirdOrderTolerance sc ^ 2 / 4 * Fintype.card σ := by rw [hs, mul_pow, hsq]; ring
  have hErrEq : (δ' + thirdOrderTolerance sc) * √(Fintype.card σ : ℝ) + e₀ + Λ * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S =
      d₀ + s := by rw [hd₀, hs]; ring
  rw [hErrEq]
  rw [hd]
  linarith [h2, hTotalSq, hip, h5, hSqAdd, h7]

end ZetaTheory.PrimePowerApproximation
