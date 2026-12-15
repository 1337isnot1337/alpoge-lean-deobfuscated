/- Reading edition
Uses the core axioms, including oriented smoothness of chart sequences, to show that the
smoothing operator commutes with the algebraic operations of the operator model under a
boundedness hypothesis.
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

theorem smoothing_commutes_with_algebra_proof : ChartAnalysisLaws → smoothingCommutesWithAlgebra := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ hIndexJ
  have hCoeffProp : ∀ l, IsOrientedSmoothChart (c l) := fun l => ((H.D1 n Z).1 _ (hp.holomorphic l)).1
  have t1 : ∀ l, IsTestFunction (A l) (cutoffMul V (χ l)) := fun l => compactSupp_cutoffScalar (hp.test l)
  have hTest : ∀ l, IsTestFunction (A l) (cutoffDerivOp G (χ l)) := fun l => compactSupp_cutoffSymbol (hp.test l)
  choose C0 p0 h0 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (t1 l) (t1 l)
  intro b hb
  obtain ⟨a, haMem, ac⟩ := (H.PointwiseActionOperators n V G Z K).2.2.2.1 b hb
  have d3 := fun l y hy => (((H.auxInput10 n V G Z).2.1 (c l) (hCoeffProp l) y hy).1 a)
  choose B β tβ eβ using fun l => (H.SmoothBump.2 n (V →L[ℂ] V) (A l) (c l).target (G.chartOperator a (c l)) (hp.test l).1 (c l).open_target (hp.sub l)
    fun y hy => ((d3 l y hy).1 haMem).contDiffWithinAt).1
  choose C1 p1 h1 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (compactSupp_mul_family (hTest l) (tβ l).2.1).1 (t1 l)
  choose approxLift p2 h2 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (hTest l) (compactSupp_mul_family (t1 l) (tβ l).2.1).2
  choose C hLF using fun l => (H.E6 n V G κ hκ).1 (B l) (β l) (tβ l)
  refine ⟨∑ l, (C0 l * |C l| + C1 l * 1 + approxLift l * 1), fun k u => ?_⟩
  have tm := mollify_bounded_one H G hκ (one_div_succ_pos k)
  have hLF := fun l => hLF l _ (one_div_succ_pos k)
  have hIndexJ := @smoothing_eq_sum_local _ _ _ _ _ _ K _ _ _ _ _ hIndexJ k
  generalize (mollify2 κ (1 / ((k : ℝ) + 1)) : (E n → V) → E n → V) = M at tm hLF hIndexJ
  have lF : ∀ l, IsCompatible3 fun f y => β l y (M f y) - M (fun z => β l z (f z)) y := fun l A f hf => by
    obtain ⟨⟨D, hD⟩, -, lin⟩ := tm A f hf
    obtain ⟨⟨D', hD'⟩, -, hTm⟩ := tm _ _ (compactSupp_apply_family (tβ l) hf.2.1)
    refine ⟨⟨_, compactSupp_sub (compactSupp_apply_family (tβ l) hD.2.1) hD'⟩, fun A' f' t hf' => ?_⟩
    have : (fun z => β l z ((t • f + f') z)) = t • (fun z => β l z (f z)) + fun z => β l z (f' z) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    funext y
    change β l y (M (t • f + f') y) - M (fun z => β l z ((t • f + f') z)) y = _
    rw [this, lin A' f' t hf', hTm _ _ t (compactSupp_apply_family (tβ l) hf'.2.1)]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_sub]
    abel
  choose twistOp n0 e0 using fun l => h0 l _ 1 zero_le_one tm
  choose commutatorTerm2 n1 e1 using fun l => h1 l _ 1 zero_le_one tm
  choose modelExists2 hErrBound13 e2 using fun l => h2 l _ 1 zero_le_one tm
  choose commutatorTerm hNormBound45 e3 using fun l => h0 l _ _ (abs_nonneg (C l)) (bounded_operator_comp (G := G) H (lF l) (hLF l))
  have sp : ∀ l α, chartConjugate G (c l) α (fun f y => β l y (M f y)) (cutoffMul V (χ l)) (K.ι u) =
      chartConjugate G (c l) α (fun f y => β l y (M f y) - M (fun z => β l z (f z)) y) (cutoffMul V (χ l)) (K.ι u) +
        chartConjugate G (c l) α (fun f => M fun z => β l z (f z)) (cutoffMul V (χ l)) (K.ι u) := fun l α =>
    localOp_add_of_eq (funext fun y => (sub_add_cancel _ _).symm)
  have hCommB : ∀ l, K.ι (b (twistOp l u)) = chartConjugate G (c l) (cutoffMul V (χ l)) (fun f y => β l y (M f y)) (cutoffMul V (χ l)) (K.ι u) := fun l => by
    funext x
    rw [ac, e0]
    unfold chartConjugate FormFiberModel.ext
    by_cases h : x ∈ (c l).source
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      by_cases hx : c l x ∈ A l
      · have g2 := H.G2 n V G
        have one : G.Γ (fromChartDeriv (c l) (c l x)) * G.Γ (toP (c l) (c l x)) = 1 := by
          rw [← g2.2.1, ((H.D1 n Z).2.2.1 (c l) (hCoeffProp l) _ (hp.sub l hx)).1, g2.1]
        have : G.Γ (fromChartDeriv (c l) (c l x)) * β l (c l x) = a x * G.Γ (fromChartDeriv (c l) (c l x)) := by
          rw [eβ l _ hx, FormFiberModel.chartOperator, (c l).left_inv h, ← mul_assoc, ← mul_assoc, one, one_mul]
        simp only [cutoffMul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
        rw [← ContinuousLinearMap.mul_apply (a x), ← this, ContinuousLinearMap.mul_apply]
      · simp only [(t1 l).2.2 _ hx, ContinuousLinearMap.zero_apply, map_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  have hCommMap : ∀ l, K.ι (twistOp l (b u)) = chartConjugate G (c l) (cutoffMul V (χ l)) (fun f => M fun z => β l z (f z)) (cutoffMul V (χ l)) (K.ι u) := fun l => by
    have : (fun z => cutoffMul V (χ l) z (G.rep (K.ι (b u)) (c l) z)) = fun z => β l z (cutoffMul V (χ l) z (G.rep (K.ι u) (c l) z)) := by
      funext z
      by_cases hz : z ∈ A l
      · rw [show K.ι (b u) = fun x => a x (K.ι u x) from funext (ac u), (d3 l z (hp.sub l hz)).2.1 (K.ι u), eβ l z hz]
        simp only [cutoffMul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
      · simp only [(t1 l).2.2 _ hz, ContinuousLinearMap.zero_apply, map_zero]
    rw [e0]
    unfold chartConjugate
    rw [this]
  have e : ∀ l, K.d (b (twistOp l u) - twistOp l (b u)) = (commutatorTerm l + commutatorTerm2 l - modelExists2 l) u := fun l => K.inj (by
    rw [differential_localOp_commutator H K (hCoeffProp l) (hp.sub l) (hp.test l) (t1 l) (lF l) (s := u) (by rw [map_sub, hCommB, hCommMap, sp, add_sub_cancel_right]),
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub, map_add, e1, e2, e3, add_sub_assoc]
    exact congrArg _ (eq_sub_of_add_eq (sp l _).symm))
  change ‖K.d (b (J k u) - J k (b u))‖ ≤ _
  rw [hIndexJ e0, hIndexJ e0, map_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (norm_add_le_of_le (hNormBound45 l) (n1 l)) (hErrBound13 l)) u

end ProjectiveVarieties2.OperatorModel
