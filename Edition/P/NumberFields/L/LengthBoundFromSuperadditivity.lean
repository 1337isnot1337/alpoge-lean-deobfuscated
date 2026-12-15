/- Reading edition
Shows that an almost superadditive hypothesis yields the stated length bound for every
pair n ≤ a, by unpacking the box data and bounding the index count by twenty.
-/

import P.NumberFields.S.ScaleToLengthReductionPart3
import P.NumberFields.U.UniformScalingForWittRelativeMassPart3
import P.NumberFields.E.ExplicitAlmostSuperadditivityHypothesis

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField ArithmeticCore.E ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem length_bound_holds_of_le (hBase20 : LatticeRealizationOfStageHypotheses) {n a : ℕ} (hna : n ≤ a) :
    lengthBoundHolds (projectiveExponent n) n a (comparisonCoefficient n a) := by
  rintro F _ _ T J hScale3 h1 hτ rfl hι hIndexJ
  have hk : 1 ≤ T.k := hScale3.card.2.2
  have hPowSplit : T.k + 1 ≤ 20 * T.k ^ 4 := (comparison_stage_parameter_bounds T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hEpsProductBound, hsN, hOneLeRoot, hs⟩ := exists_scaling_for_mass_comparison T.dep T.n a (20 * T.k ^ 4) hScale3.ne hScale3.dep hι hna (by omega)
  obtain ⟨-, hkm2, hBetaPos2, hmN⟩ :=
    comparison_stage_parameter_bounds T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hOneLeRoot
  have hH : satisfiesStageHypotheses T s (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) := ⟨hScale3, hτ, hkm2, hBetaPos2, hEpsProductBound, hsN, hmN⟩
  intro M hM hLeJ
  have hJNonneg : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have hkReal : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg hkReal h
    linarith [log_norm_nonneg M]
  have hMLe3 : logNorm2 M ≤ ((2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm2) hJNonneg)
  obtain ⟨q, hq, hTwoLe7, hy⟩ := hBase20 F T s (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) J hH h1 hIndexJ M hM hMLe3
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hTwoLe7
  refine ⟨q, hq, hTwoLe7, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, hTau9, hFoundation3, hU, hFApplied, hProdNonneg, hSigmaMem, hR⟩ :=
    hy y e hV
  obtain ⟨hkLe, hNCubeLe, hkp, hDiff10⟩ :=
    comparison_scale_and_prime_bounds T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hOneLeRoot hsN hProdNonneg hSigmaMem
  refine ⟨p, hp, inverseFrobeniusTwist p T.n τ, s.N * σ, hpq, is_unit_inverse_frobenius_twist hTau9, hkp, hkLe, hNCubeLe, fun y' hy' => ?_⟩
  have hYPowMulLe : ∀ v l', (q : ResidueClosureWittVectors p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => recover_value_from_twist (hScale3.dep l').1 (hScale3.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have hYNonneg : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYPowMulLe T.o l'
    rw [hV.zero, hV.small T.o hScale3.zero] at h
    simpa using h
  have hEstimate34 := approximate_rules_of_valuation_control L hH (normalized_logNorm_mem_Icc hτ hJPos hV) ξ Z w σ _ hYNonneg (hR _ hYPowMulLe)
  obtain ⟨hLowerBound, hLabelEstimate⟩ := hs p W ζ ξ σ l Z w y' hFoundation3 hU hFApplied hDiff10 hSigmaMem
  intro r hr
  obtain ⟨hS, hK, hUpAtomCount, hGamma, hGammaBound, hlen, hLabelBound⟩ := isWindowWeight.rule_component_bounds_of_wellFormed T hScale3 (20 * T.k ^ 4) (by omega) r hr
  have hDeg5 := normalized_logNorm_mem_Icc hτ hJPos hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm2 (y r.z f.ϖ) / J * f.g ∧ logNorm2 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have hFirst := hDeg5 f hf
    have h2' := hLabelBound f hf
    refine ⟨mul_nonneg hFirst.1 h2'.1, ?_⟩
    have := mul_le_mul hFirst.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hCNonneg, hC⟩ := list_sum_bounds_of_length_le r.pl (fun f => logNorm2 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hSumLe := comparison_rule_error_le_inv_k T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hLowerBound hCNonneg hC hGamma hGammaBound
  have hValuePos : 0 < scaledRelativeMass ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * scaledRelativeMass ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hAtomOne : atomCount r.S = 1 := rfl
  have ht := isWindowWeight.weighted_ratio_error_bound r.pl (fun f => logNorm2 (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ f.P))
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => normalizedDimensionGain p T.dep (s.N * σ) y' r.S f.P)
    (fun f => normalizedDimensionGain p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ (r.K T.o)))
    (normalizedDimensionGain p T.dep (s.N * σ) y' r.S (r.K T.o)) (scaledRelativeMass ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hValuePos (by positivity) (fun f hf => (hc f hf).1)
    (hLabelEstimate _ _ hS hK (by rw [hAtomOne]; omega))
    (fun f hf => ⟨hLabelEstimate _ _ hS (hLabelBound f hf).2.2.1 (by have := (hLabelBound f hf).2.2.2.1; rw [hAtomOne]; omega),
      hLabelEstimate _ _ hS (hLabelBound f hf).2.2.2.2 (by rw [hAtomOne]; show 1 + 1 ≤ _; omega)⟩)
    (hEstimate34 r hr)
  exact ht.trans (add_le_add le_rfl hSumLe)

end ArithmeticCore.NumberFields.ExplicitAbc
