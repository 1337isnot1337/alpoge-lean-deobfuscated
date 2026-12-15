/- Reading edition
Shows that the pair (1, X) is valuation compatible, and that for odd exponent sums with
pairwise large sums there is a compatible pair with controlled degree and exponents.
-/

module

public import P.Zeta.V.ValuationCompatibleWeights
public import P.Zeta.W.WeightedSupportRationalModel
public import P.Zeta.M.MarkedPointsClosureTransport

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ValuationCompatibleWeights

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.WeightedSupport2 ZetaTheory.Filter ZetaTheory.Filter.TransportedFamily

theorem base_pair_compatible {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    HasPrescribedRamificationAndValue p 1 X (fun _ => 1) (some 0) ∧ pairDegree (1 : (ZMod p)[X]) X = 1 := by
  have hl : pairDegree (1 : (ZMod p)[X]) X = 1 := LineLawOnPrimitiveLifts.pairDegree_one_X
  refine ⟨⟨isCoprime_one_left, hl.ge, fun v _ => ?_, ?_⟩, hl⟩
  · obtain ⟨h1, h2⟩ := LineLawOnPrimitiveLifts.fixed_point_map_embedding (1 : (ZMod p)[X]) X _ (LineLawOnPrimitiveLifts.projectivePairEval_one_X _)
    refine ⟨h1, ?_⟩
    rw [h2, hl, LineLawOnPrimitiveLifts.vanishingOrder_target_one_X]
  · rw [LineLawOnPrimitiveLifts.eval_projectiveEmbedding_comm, LineLawOnPrimitiveLifts.projectivePairEval_one_X]

theorem exists_compatible_pair {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (e : Fin 3 → ℕ) (d : ℕ) (hsum : ∑ v, e v = 2 * d + 1)
    (hDegreeLtPairSum : ∀ v v', v ≠ v' → d < e v + e v') :
    ∃ (f g : (ZMod p)[X]) (e' : Fin 3 → ℕ) (t : IntegralProjectivePoint), HasPrescribedRamificationAndValue p f g e' t ∧ (∀ v, e' v ≤ e v) ∧
      ∑ v, e v + 2 * pairDegree f g + 1 ≤ 2 * ∑ v, e' v := by
  classical
  have hSumEq : ∑ x ∈ nodeLevels p, e (nodeIndex p x) = 2 * d + 1 := by
    rw [LineLawOnPrimitiveLifts.sum_marked_points (p := p) (fun v => e v)]; exact hsum
  have hDistinctSumGt : ∀ x ∈ nodeLevels p, ∀ y ∈ nodeLevels p, x ≠ y → d < e (nodeIndex p x) + e (nodeIndex p y) := by
    intro x hx y hy hxy
    refine hDegreeLtPairSum _ _ fun h => hxy ?_
    rw [← LineLawOnPrimitiveLifts.point_of_markedIndex hx, ← LineLawOnPrimitiveLifts.point_of_markedIndex hy, h]
  obtain ⟨f, g, hcop, hDecomp, hgSpec4, c, hc, hN⟩ :=
    ZetaTheory.WeightedSupport2.exists_model_for_weighted_support (nodeLevels p) (LineLawOnPrimitiveLifts.card_marked_points (p := p)) (fun x => e (nodeIndex p x)) d hSumEq hDistinctSumGt
  obtain ⟨e', hePrimeDef⟩ : ∃ e' : Fin 3 → ℕ, ∀ v, e' v = e v - c (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := LineLawOnPrimitiveLifts.exists_preimage3 (p := p) (projectivePairEval f g (IntegralProjectivePoint.weightLevelSet p (some 0)))
  refine ⟨f, g, e', t, ⟨hcop, hDecomp, fun v hv => ?_, ?_⟩, fun v => by rw [hePrimeDef]; exact Nat.sub_le _ _, ?_⟩
  · rw [hePrimeDef] at hv ⊢
    have hlt : c (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)) < e (nodeIndex p (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v))) := by
      rw [LineLawOnPrimitiveLifts.markedIndex_of_point (p := p)]; omega
    obtain ⟨hNLeft, hNRight⟩ := (hN _ (LineLawOnPrimitiveLifts.marked_point_mem v)).2 hlt
    obtain ⟨h1, h2⟩ := LineLawOnPrimitiveLifts.fixed_point_map_embedding f g _ hNLeft
    refine ⟨h1, ?_⟩
    rw [h2]
    rw [LineLawOnPrimitiveLifts.markedIndex_of_point (p := p)] at hNRight
    exact hNRight
  · rw [ht, LineLawOnPrimitiveLifts.eval_projectiveEmbedding_comm]
  · have hSumReindex : ∑ x ∈ nodeLevels p, c x = ∑ v, c (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)) := by
      rw [← LineLawOnPrimitiveLifts.sum_marked_points (p := p) (fun v => c (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)))]
      exact Finset.sum_congr rfl fun x hx => by rw [LineLawOnPrimitiveLifts.point_of_markedIndex hx]
    have key : ∑ v, e v ≤ ∑ v, e' v + ∑ v, c (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by rw [hePrimeDef]; omega
    rw [hSumReindex] at hc
    omega

end ZetaTheory.Filter.ValuationCompatibleWeights
