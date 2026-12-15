/- Reading edition
Combines the bundled chart and operator inputs to prove that the smoothing operators
commute with the differential operator on sections, using smoothness of all oriented
charts.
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

theorem smoothing_commutes_with_d : ChartAnalysisLaws → smoothingCommutesWithD := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ hKappa
  have hCoeffProp : ∀ l, IsOrientedSmoothChart (c l) := fun l => ((H.D1 n Z).1 _ (hp.holomorphic l)).1
  have t1 : ∀ l, IsTestFunction (A l) (cutoffMul V (χ l)) := fun l => compactSupp_cutoffScalar (hp.test l)
  have hTest : ∀ l, IsTestFunction (A l) (cutoffDerivOp G (χ l)) := fun l => compactSupp_cutoffSymbol (hp.test l)
  choose C0 p0 h0 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (hTest l) (t1 l)
  choose approxLift p2 h2 using fun l => H.hJNonneg7 n V G Z K (c l) (A l) _ _ (hCoeffProp l) (hp.sub l) (t1 l) (hTest l)
  have tm := fun k => mollify_bounded_one H G hκ (one_div_succ_pos k)
  choose twistOp n0 e0 using fun k l => h0 l _ 1 zero_le_one (tm k)
  choose commutatorTerm2 n1 e1 using fun k l => h1 l _ 1 zero_le_one (tm k)
  choose modelExists2 hNormBound47 e2 using fun k l => h2 l _ 1 zero_le_one (tm k)
  have dX := fun k l u => differential_localOp_commutator H K (hCoeffProp l) (hp.sub l) (hp.test l) (t1 l) (uniformizationHoms_of_bounded (tm k)) (e0 k l u)
  refine ⟨⟨∑ l, (C1 l * 1 + approxLift l * 1), fun k u => ?_⟩, fun k => ?_⟩
  · obtain ⟨C, h5⟩ := H.integralEstimate.2 n V G κ hκ
    have e : ∀ l, K.d (twistOp k l u) - twistOp k l (K.d u) = (commutatorTerm2 k l + modelExists2 k l) u := fun l => K.inj (by
      rw [map_sub, ContinuousLinearMap.add_apply, map_add, dX, e0, e1, e2,
        localOp_congr_of_eq (F := fun f => G.fullOperator (mollify2 κ (1 / ((k : ℝ) + 1)) f)) (F₁ := fun f => mollify2 κ (1 / ((k : ℝ) + 1)) (G.fullOperator f))
          (h5 _ (one_div_succ_pos k) _ _ (compactSupp_rep_family H K (hCoeffProp l) (hp.sub l) (t1 l) u)).2.2.2.2.2.1,
        localOp_cutoff_commutator H K (hCoeffProp l) (hp.sub l) (hp.test l) (uniformizationHoms_of_bounded (tm k))]
      abel)
    change ‖K.d (J k u) - J k (K.d u)‖ ≤ _
    rw [smoothing_eq_sum_local K hKappa (e0 k), smoothing_eq_sum_local K hKappa (e0 k), map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ => e l,
      ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le_of_le _ fun l _ => norm_add_le_of_le (n1 k l) (hNormBound47 k l)) u
  · obtain ⟨C, hCSpec⟩ := (H.E6 n V G κ hκ).2 _ (one_div_succ_pos k)
    choose commutatorTerm sampleDegrees e3 using fun l => h0 l _ _ (abs_nonneg C) (bounded_operator_comp (G := G) H (uniformizationHoms_of_bounded (tm k)) fun A f hf => (hCSpec A f hf).1)
    refine ⟨‖∑ l, (commutatorTerm l + commutatorTerm2 k l)‖, fun u => ?_⟩
    have e : ∀ l, K.d (twistOp k l u) = (commutatorTerm l + commutatorTerm2 k l) u := fun l => K.inj (by
      rw [ContinuousLinearMap.add_apply, map_add, dX, e3, e1])
    change ‖K.d (J k u)‖ ≤ _
    rw [smoothing_eq_sum_local K hKappa (e0 k), map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_opNorm _ u

end ProjectiveVarieties2.OperatorModel
