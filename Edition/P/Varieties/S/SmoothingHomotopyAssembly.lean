/- Reading edition
Shows that the bundled analytic and chart inputs imply a smoothing homotopy property,
where each smoothing operator differs from the identity by a small chain homotopy plus a
small remainder.
-/

import P.Varieties.C.CutoffMollifierCommutatorIdentities

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel
open MaskPayloadIndex

theorem smoothing_homotopy_of_inputs : ChartAnalysisLaws → smoothingHomotopyToIdentity := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ hKappa
  have hCoeffProp : ∀ l, IsOrientedSmoothChart (c l) := fun l => ((H.D1 n Z).1 _ (hp.holomorphic l)).1
  have t1 : ∀ l, IsTestFunction (A l) (cutoffMul V (χ l)) := fun l => compactSupp_cutoffScalar (hp.test l)
  have hTest : ∀ l, IsTestFunction (A l) (cutoffDerivOp G (χ l)) := fun l => compactSupp_cutoffSymbol (hp.test l)
  choose C0 p0 h0 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (hTest l) (t1 l)
  choose approxLift p2 h2 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (t1 l) (hTest l)
  obtain ⟨C, h5⟩ := H.integralEstimate.2 n V G κ hκ
  intro ε hε
  have ev : ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, M * (1 / ((k : ℝ) + 1)) ≤ ε := fun M =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).eventually (eventually_le_nhds (by simpa using hε))
  have part : ∀ u : Z.M → V, ∑ l, chartConjugate G (c l) (cutoffMul V (χ l)) id (cutoffMul V (χ l)) u = u := fun u => by
    funext x
    have : ∀ l, chartConjugate G (c l) (cutoffMul V (χ l)) id (cutoffMul V (χ l)) u x = (c l).source.indicator (fun x => χ l (c l x) ^ 2) x • u x := fun l => by
      by_cases h : x ∈ (c l).source
      · have := (((H.D2 n V G Z).1 u x).2 (c l) (hCoeffProp l) h).1
        simp only [chartConjugate, FormFiberModel.ext, Set.indicator_of_mem h, id, cutoffMul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
          ContinuousLinearMap.map_smul_of_tower, ← this, smul_smul, sq]
      · simp only [chartConjugate, FormFiberModel.ext, Set.indicator_of_notMem h, zero_smul]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_smul, hp.sum, one_smul]
  filter_upwards [ev ((∑ l, C0 l) * |C|), ev ((∑ l, (approxLift l + C1 l)) * |C|)] with k hKLarge3 b1
  have hGrowth : boundedLocalOperator (G.hom κ (1 / ((k : ℝ) + 1))) (|C| * (1 / ((k : ℝ) + 1))) := fun A f hf =>
    have := h5 _ (one_div_succ_pos k) A f hf
    ⟨⟨_, this.2.1⟩, this.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (one_div_succ_pos k).le)
      (Real.sqrt_nonneg _)), fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').2.1⟩
  have pos := mul_nonneg (abs_nonneg C) (one_div_succ_pos k).le
  choose homotopy2 n0 e0 using fun l => h0 l _ _ pos hGrowth
  choose hOneLeY6 n1 e1 using fun l => h1 l _ _ pos hGrowth
  choose upperPart hNormBound46 e2 using fun l => h2 l _ _ pos hGrowth
  refine ⟨∑ l, homotopy2 l, ∑ l, (upperPart l - hOneLeY6 l), (norm_sum_le_of_le _ fun l _ => n0 l).trans ?_,
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (hNormBound46 l) (n1 l)).trans ?_, fun u => K.inj ?_⟩
  · rwa [← Finset.sum_mul, ← mul_assoc]
  · simp only [← add_mul]
    rwa [← Finset.sum_mul, ← mul_assoc]
  · have e : ∀ l, chartConjugate G (c l) (cutoffMul V (χ l)) (mollify2 κ (1 / ((k : ℝ) + 1))) (cutoffMul V (χ l)) (K.ι u) -
        chartConjugate G (c l) (cutoffMul V (χ l)) id (cutoffMul V (χ l)) (K.ι u) = K.ι (K.d (homotopy2 l u) + homotopy2 l (K.d u) + (upperPart l - hOneLeY6 l) u) := fun l => by
      have q := (h5 _ (one_div_succ_pos k) _ _ (compactSupp_rep_family H K (hCoeffProp l) (hp.sub l) (t1 l) u)).2.2.2.2.2.2.1
      rw [ContinuousLinearMap.sub_apply, map_add, map_add, map_sub,
        differential_localOp_commutator H K (hCoeffProp l) (hp.sub l) (hp.test l) (t1 l) (uniformizationHoms_of_bounded hGrowth) (e0 l u), e0, e1, e2,
        localOp_add_of_eq (F := mollify2 κ (1 / ((k : ℝ) + 1))) (F₁ := fun f => G.fullOperator (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.fullOperator f))
          (F₂ := id) (eq_add_of_sub_eq q),
        localOp_add_of_eq (F := fun f => G.fullOperator (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.fullOperator f))
          (F₁ := fun f => G.fullOperator (G.hom κ (1 / ((k : ℝ) + 1)) f)) (F₂ := fun f => G.hom κ (1 / ((k : ℝ) + 1)) (G.fullOperator f)) rfl,
        localOp_cutoff_commutator H K (hCoeffProp l) (hp.sub l) (hp.test l) (uniformizationHoms_of_bounded hGrowth)]
      abel
    change K.ι (J k u - u) = K.ι (K.d ((∑ l, homotopy2 l) u) + (∑ l, homotopy2 l) (K.d u) + (∑ l, (upperPart l - hOneLeY6 l)) u)
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum K.d,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib,
      part, map_sub, hKappa]

end ProjectiveVarieties2.OperatorModel
