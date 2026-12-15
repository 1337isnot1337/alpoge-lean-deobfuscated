/- Reading edition
For a filtration of finite degree, finds a level e bounding the ℓ-adic relative index of
stacked node jets against coefficient images plus cofactor images, by discriminant
valuations, local joint terms and any ε.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights
public import P.Zeta.L.LocalDefectAndRelativeIndexLemmas
public import P.ZeroEstimates.F.FrobeniusLiftGrowthUnderIntegerMaps
public import P.Zeta.S.StackedSubspaceRelativeIndex
public import P.Zeta.N.NodeSliceInclusions
public import P.Zeta.P.PolynomialMultiplicationRelativeBound
public import P.Zeta.N.NodeFactorValuations

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.CofactorRelative

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial StackedRelative
open scoped ENNReal

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem exists_rel_stack_le (ℓ : Nat.Primes) {𝔟 : SaturatedFamily A.M} (hFamily14 : 𝔟.HasFiniteDegree) {b i : ℕ}
    (hb : 1 ≤ b) (hBLeI : b ≤ i) (hi : i ≤ 2 * F.radius8) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      (A.pl ℓ).T.rel (SubmoduleModel.Sub.stack fun v => A.placeImage ℓ (𝔟.jets (F.E.g v) b))
          ((A.placeImage ℓ (𝔟.b e)).map (F.taylorCoeffMatrix2 b e) ⊔
            SubmoduleModel.Sub.stack fun v => (A.placeImage ℓ (𝔟.jets (F.E.g v) b)).map
              (multMatrix (((F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) ≤
        ENNReal.ofReal (𝔟.growthRate * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ)) +
          ENNReal.ofReal (∑ v, F.localValuationWeight ℓ v * ZeroEstimates.localDefect2 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  classical
  have hρ : 0 ≤ 𝔟.growthRate := growth_rate_nonneg2 hFamily14
  have hWeightNonneg : ∀ m, 0 ≤ F.localValuationWeight ℓ m := fun m => by unfold UniformNodeData.localValuationWeight; positivity
  have hSecondJointNonneg : ∀ m : Fin k, 0 ≤ ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b := fun m => ZeroEstimates.local_defect_nonneg ℓ hFamily14 _ _
  choose f' c hc0 hcSpec hqf using fun m => exists_inverse_truncation F ℓ hBLeI hi m
  have hk : 0 < k := by have := F.two_le; omega
  have hS0 : 0 < ∑ m, (F.localValuationWeight ℓ m + 1) :=
    Finset.sum_pos (fun m _ => by linarith [hWeightNonneg m]) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδ, hDeltaMulSumEqEps⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ m, (F.localValuationWeight ℓ m + 1) = ε :=
    ⟨ε / ∑ m, (F.localValuationWeight ℓ m + 1), div_pos hε hS0, div_mul_cancel₀ ε hS0.ne'⟩
  have hEventuallyGrowthLower : ∀ᶠ e' in Filter.atTop, ∀ m : Fin k,
      b * 𝔟.growthRate - ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b - δ < (A.pl ℓ).T.growthRate (nodeCoefficientImage F ℓ 𝔟 b e' m) :=
    Filter.eventually_all.2 fun m =>
      (tendsto_growth_nodeCoefficientImage F ℓ hFamily14 b m).eventually (lt_mem_nhds (by linarith))
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.1 hEventuallyGrowthLower
  have hBoundAtE := hE E le_rfl
  refine ⟨E + k * b, ?_⟩
  have hJC : ∀ v, nodeJetSpace F ℓ 𝔟 b v ∈ (A.pl ℓ).T.C (Fin b) := fun v => (A.pure2 ℓ _).1.1
  have hB : coefficientImage F ℓ 𝔟 b (E + k * b) ⊔ growthMatchingClosure F ℓ 𝔟 b i ∈ (A.pl ℓ).T.C (Fin b × Fin k) :=
    ((A.pl ℓ).T.C _).supClosed ((A.pl ℓ).T.mapMem _ _ (A.pure2 ℓ _).1.1)
      (stack_mem_closed _ _ fun v => (A.pl ℓ).T.mapMem _ _ (hJC v))
  have hSupLe := sup_le (coefficientImage_le_stack F ℓ 𝔟 b (E + k * b)) (cofactorStack_le_stack F ℓ 𝔟 b i)
  have hsplit := rel_stack_le_sum (A.pl ℓ).T (nodeJetSpace F ℓ 𝔟 b) hJC hB hSupLe _
    (fun m => map_lowerFactor_le_slice F ℓ 𝔟 hBLeI (e' := E) (e := E + k * b) le_rfl m)
  have hNodeRel : ∀ m : Fin k, (A.pl ℓ).T.rel (nodeJetSpace F ℓ 𝔟 b m)
      ((nodeCoefficientImage F ℓ 𝔟 b E m ⊔ (nodeJetSpace F ℓ 𝔟 b m).map (multMatrix (remainingNodeFactor F b i m) b b)).map
        (multMatrix (lowerNodeFactor F b m) b b)) ≤
      ENNReal.ofReal (padicValInt ℓ ((lowerNodeFactor F b m).coeff 0) * (b * 𝔟.growthRate)) +
        ENNReal.ofReal (F.localValuationWeight ℓ m * (ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ)) := by
    intro m
    refine (rel_map_sup_le F ℓ hFamily14 m ((A.pl ℓ).T.mapMem _ _ (A.pure2 ℓ _).1.1)
      (nodeCoefficientImage_le F ℓ 𝔟 b E m) (lowerNodeFactor F b m) (remainingNodeFactor F b i m) (f' m) (lowerNodeFactor_coeff_zero_ne F b m)
      (hc0 m) (hqf m)).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hBoundAtE m
    have h3 : 0 ≤ ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ := by linarith [hSecondJointNonneg m]
    calc ((padicValInt ℓ (c m) : ℕ) : ℝ) * (b * 𝔟.growthRate - (A.pl ℓ).T.growthRate (nodeCoefficientImage F ℓ 𝔟 b E m))
        ≤ ((padicValInt ℓ (c m) : ℕ) : ℝ) * (ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ F.localValuationWeight ℓ m * (ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_right (hcSpec m) h3
  have hValCoeffMulGrowthSum : ∑ m, (padicValInt ℓ ((lowerNodeFactor F b m).coeff 0) : ℝ) * (b * 𝔟.growthRate) =
      𝔟.growthRate * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) := by
    rw [← Finset.sum_mul, sum_padicVal_lowerNodeFactor F ℓ b]
    ring
  have hWeightedJointSumLe : ∑ m, F.localValuationWeight ℓ m * (ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) ≤
      (∑ v, F.localValuationWeight ℓ v * ZeroEstimates.localDefect2 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ε := by
    have hle : δ * ∑ m, F.localValuationWeight ℓ m ≤ ε := by
      rw [← hDeltaMulSumEqEps]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by linarith) hδ.le
    have heq : ∑ m, F.localValuationWeight ℓ m * (ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) =
        (∑ v, F.localValuationWeight ℓ v * ZeroEstimates.localDefect2 ℓ 𝔟 (F.node v : ZMod ℓ) b) + δ * ∑ m, F.localValuationWeight ℓ m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  show (A.pl ℓ).T.rel (SubmoduleModel.Sub.stack (nodeJetSpace F ℓ 𝔟 b)) (coefficientImage F ℓ 𝔟 b (E + k * b) ⊔ growthMatchingClosure F ℓ 𝔟 b i) ≤ _
  refine (hsplit.trans (Finset.sum_le_sum fun m _ => hNodeRel m)).trans ?_
  rw [Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hρ)),
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (hWeightNonneg m) (by linarith [hSecondJointNonneg m])),
    hValCoeffMulGrowthSum, add_assoc]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal hWeightedJointSumLe).trans ENNReal.ofReal_add_le)

end ZetaTheory.Probabilistic.CofactorRelative
