/- Reading edition
Derives the scale to length reduction for the construction associated with two natural
number functions satisfying the prescribed hypotheses.
-/

import P.NumberFields.A.ApproximateRulesFromValuationControlPart3
import P.NumberFields.I.InverseFrobeniusTwistsOfWittMapsPart3
import P.NumberFields.N.NormalizedLogNormBoundsPart3
import P.Arithmetic.C.ComparisonToRuleParameterBoundsPart2
import P.Arithmetic.W.WeightedSumScalingErrorPart2

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory ArithmeticCore.E ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem combined_rule_system_reduction : CombinedRuleSystemReduction := by
  intro D P hD hP F _ _ T J hScale3 hKey2 hτ hIndexJ
  have hk : 1 ≤ T.k := hScale3.card.2.2
  have hPowSplit : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, hEpsProductBound, hsN, hOneLeRoot, hs⟩ := hD T.dep T.n k' hScale3.ne hScale3.dep
    (by have := hScale3.card.1; omega) (by have := hScale3.card.2.1; omega)
  obtain ⟨-, hkm2, hBetaPos2, hmN⟩ := comparison_stage_parameter_bounds T.k (D k') m s.A s.N hk rfl hsA hsN hOneLeRoot
  have hH : satisfiesStageHypotheses T s m := ⟨hScale3, hτ, hkm2, hBetaPos2, hEpsProductBound, hsN, hmN⟩
  intro M hM hLeJ
  have hJNonneg : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((log_norm_nonneg M).trans hLeJ) (by exact_mod_cast hk)
  have hMLe3 : logNorm2 M ≤ (m : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm2) hJNonneg)
  obtain ⟨q, hq, hTwoLe7, hy⟩ := hP F T s m J hH hKey2 hIndexJ M hM hMLe3
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hTwoLe7
  refine ⟨q, hq, hTwoLe7, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, hTau9, hFoundation3, hU, hFApplied, hProdNonneg, hSigmaMem,
    hR⟩ := hy y e hV
  obtain ⟨hkLe, hNCubeLe, hkp, hSampleBound⟩ := comparison_scale_and_prime_bounds T.k (D k') m p s.N σ hk rfl hOneLeRoot hsN hProdNonneg hSigmaMem
  refine ⟨p, hp, inverseFrobeniusTwist p T.n τ, s.N * σ, hpq, is_unit_inverse_frobenius_twist hTau9, hkp, hkLe, hNCubeLe,
    fun y' hy' => ?_⟩
  have hYPowMulLe : ∀ v l', (q : ResidueClosureWittVectors p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    recover_value_from_twist (hScale3.dep l').1 (hScale3.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have hYNonneg : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYPowMulLe T.o l'
    rw [hV.zero, hV.small T.o hScale3.zero] at h
    simpa using h
  have hDepthOne := normalized_logNorm_mem_Icc hτ hJPos hV
  have hEstimate34 := approximate_rules_of_valuation_control L hH hDepthOne ξ Z w σ _ hYNonneg (hR _ hYPowMulLe)
  obtain ⟨hLowerBound, hLabelEstimate⟩ := hs p W ζ ξ σ l Z w y' hFoundation3 hU hFApplied hSampleBound hSigmaMem
  have hValuePos : 0 < scaledRelativeMass ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hLowerBound) (Nat.cast_nonneg _)
  have hatom : ∀ a : Constraint T.ι T.V, atomCount (LatticeExpression.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, hUpAtomCount, hGamma, hGammaBound, hlen, hLabelBound⟩ := isWindowWeight.rule_component_bounds_of_wellFormed T hScale3 k' (by omega) r hr
  have hAtomOne : atomCount r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm2 (y r.z f.ϖ) / J * f.g ∧
      logNorm2 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨hdNonneg, hBasicBound⟩ := hDepthOne r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hLabelBound f hf
    have hKCube : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg hdNonneg hg0,
      ((mul_le_mul hBasicBound hgk hg0 zero_le_one).trans_eq (one_mul _)).trans hKCube⟩
  obtain ⟨hCNonneg, hC⟩ := list_sum_bounds_of_length_le r.pl (fun f => logNorm2 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have hSumLe := comparison_rule_error_le_inv_k T.k (D k') m _ r.γ _ hk rfl hLowerBound hCNonneg hC hGamma hGammaBound
  have ht := isWindowWeight.weighted_ratio_error_bound r.pl (fun f => logNorm2 (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ f.P))
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S)
      (evalScaledStage ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => normalizedDimensionGain p T.dep (s.N * σ) y' r.S f.P)
    (fun f => normalizedDimensionGain p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ (r.K T.o)))
    (normalizedDimensionGain p T.dep (s.N * σ) y' r.S (r.K T.o)) (scaledRelativeMass ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) hValuePos (by positivity) (fun f hf => (hc f hf).1)
    (hLabelEstimate _ _ hS hK (by rw [hAtomOne]; omega))
    (fun f hf => by
      obtain ⟨-, -, hWithinBounds, hAtomCountLe, hAtomBound3⟩ := hLabelBound f hf
      exact ⟨hLabelEstimate _ _ hS hWithinBounds (by rw [hAtomOne]; omega),
        hLabelEstimate _ _ hS hAtomBound3 (by rw [hAtomOne, hatom]; omega)⟩)
    (hEstimate34 r hr)
  exact ht.trans (add_le_add le_rfl hSumLe)

end ArithmeticCore.NumberFields
