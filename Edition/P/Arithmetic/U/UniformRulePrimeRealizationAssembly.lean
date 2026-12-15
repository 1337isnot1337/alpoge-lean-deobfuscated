/- Reading edition
Combines weighted rule inequalities, relative approximation, arithmetic bounds, and
perturbation estimates to derive uniform rule prime realization from uniform lifted model
realization.
-/

import P.Arithmetic.L.LiftedRuleRealizationCriteria

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem rule_realization_of_weighted_bounds (hR : weightedRuleInequality) (hRadius : ruleRelativeApproximationBounds) (hDataZ : liftCongrZeroAtOrigin) (hAux6 : wellFormedRuleBounds) (hD : rulePieceHeightRatioBounds)
    (hJPrime : scalePosOfPrimeUpperBound) (h5 : listSumBoundsOfLengthLe) (hT4 : weightedRulePerturbationBound) (hE : combinedRuleErrorBound) : liftedModelToRuleRealization := by
  intro F hF T s m hT hτ hkm hA hε hN hmN J hBound M hM hLeJ
  have hH : satisfiesStageHypotheses T s m := ⟨hT, hτ, hkm, hA, hε, hN, hmN⟩
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hBound
  obtain ⟨q, hq, hQSpec, hTwoLe, hQConclusion⟩ := hF T s m hT hτ hkm hA hε hN hmN J hBound M hM hLeJ
  have hJPos : 0 < J := hJPrime q J hq hJNonneg hTwoLe
  refine ⟨q, hq, hQSpec, hTwoLe, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hQConclusion y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hExistsE, hU, hProdNonneg, hSigmaMem, hReductionBound⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hExistsE, hU, hProdNonneg, hSigmaMem, fun y' hy' => ?_⟩
  have h0 := hDataZ T _ J q y e p y' hT hV hy'
  have hrd := hRadius T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hReductionBound y' hy')
  have hDApplied := hD T _ J q y e hT hJPos hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hRApplied := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hListSpec, hListAux, hlen, hListConclusion⟩ := hAux6 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have hFactorEstimate := hDApplied r hr f hf
    have h2' := hListConclusion f hf
    refine ⟨mul_nonneg hFactorEstimate.1 h2'.1, ?_⟩
    have := mul_le_mul hFactorEstimate.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨constantValue, hC⟩ := h5 r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hRSecond⟩ := hrd r hr
  have ht := hT4 r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' f.P))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hRSecond hRApplied
  have he := hE T.k m _ r.γ s.N hk hkm hmN constantValue hC hListSpec hListAux
  exact ht.trans (add_le_add le_rfl he)

theorem rule_realization_of_lifted_estimates (hLeAux2 : liftedAtomCountBound) (h1b : ruleJoinCountAndPieceBounds) (hArith2 : fixedScaleAtomBounds) (h2b : falseLiftAtomBoundsAndSupport) (hTwoPow3 : trueThresholdAtomBoundsAndSupport) (hTwoPow : liftedEvalLeM)
    (hExpBound : evalMLeSingle) (h2f : ruleJoinEvalLowerBounds) (h3a : supportedPsiLowerBound) (hEstimate5 : psiLowerBoundToIoUpperBound) (hFactBound : deriveThresholdFiniteIndexBound) (hFourB : deriveRulePieceFiniteIndexBound) (hFour5 : deriveWeightedRuleInequality) (hFifthIterate : mappedLiftEvaluationIdentity)
    (hMulBound13 : liftCongrZeroAtOrigin) (hFiveCast : deriveRuleExpressionListBounds) (hGrowthEstimate8 : relativeValuePerturbationBound) (hSmall3 : deriveRuleRelativeApproximation) (hFlowAux : weightedRulePerturbationBound) (hGrowthAux14 : combinedRuleErrorBound)
    (hAux6 : wellFormedRuleBounds) (hD : rulePieceHeightRatioBounds) (hJPrime : scalePosOfPrimeUpperBound) (h5 : listSumBoundsOfLengthLe) : liftedModelToRuleRealization :=
  have hDerived := hEstimate5 h3a
  have hCombined := hFactBound hDerived hArith2 hTwoPow3 h2b hLeAux2 h1b hAux6
  have hPl := hFourB hDerived hCombined h2b hTwoPow3 hLeAux2 h1b hAux6 h2f
  have hConclusion := hFiveCast hLeAux2 h2b hTwoPow3 h1b hAux6
  rule_realization_of_weighted_bounds (hFour5 hPl h3a h2b hTwoPow3 hLeAux2 hTwoPow hExpBound h1b hAux6 h2f) (hSmall3 hFifthIterate hConclusion hGrowthEstimate8) hMulBound13 hAux6 hD hJPrime h5 hFlowAux hGrowthAux14

end ArithmeticCore.E.LiftedConstraints
