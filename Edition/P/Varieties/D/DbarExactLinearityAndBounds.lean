/- Reading edition
Shows locally ∂̄ exact forms are closed under complex linear combinations and the weighted
form map is additive, then derives a linear norm bound for the deformation map.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.E.ElementaryNormAndLinearityLemmas

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

theorem FormFiber.map_smul_add {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V) (L : ComplexLinearPullFacts) (a : ℂ)
    (X Y : E n →L[ℝ] E n) : G.endoAction (a • X + Y) = a • G.endoAction X + G.endoAction Y := by
  unfold FormFiberModel.endoAction
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : coordProj2 j ∘L complexLinearPart3 (a • X + Y) = a • (coordProj2 j ∘L complexLinearPart3 X) + coordProj2 j ∘L complexLinearPart3 Y := by
    rw [((L n).2.2 a X Y).1]
    exact FormFiber.proj_comp_smul_add j a _ _
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem FormFiber.is_locally_dbar_exact_add_smul (h : ChartAnalysisLaws) {n : ℕ} (Z : KahlerManifold n) {μ μ' : Z.M → E n →L[ℝ] E n} (h1 : IsLocallyDbarExact μ) (h2 : IsLocallyDbarExact μ') (a : ℂ) :
    IsLocallyDbarExact (a • μ + μ') := fun x => by
  obtain ⟨c, W, hW⟩ := h1 x
  obtain ⟨c', W', hW'⟩ := h2 x
  obtain ⟨U, l⟩ : ∃ U, IsLocalRepresentative μ' c U x := ⟨_, (h.HolomorphicChartDerivatives n Z c' c x hW'.1 hW.1 hW'.2.1 hW.2.1).1 μ' W' hW'⟩
  refine ⟨c, a • W + U, hW.1, hW.2.1, ?_⟩
  filter_upwards [hW.2.2, l.2.2, c.open_target.mem_nhds (c.map_source hW.2.1)] with y p q t
  have e1 : chartEndo (a • μ + μ') c y = a • chartEndo μ c y + chartEndo μ' c y :=
    FormFiber.chartConjugate ((h.hGNonneg8 n).1 _ (((h.D1 n Z).1 c hW.1).2 y t).2).2.1 a (μ (c.symm y)) (μ' (c.symm y)) (toP c y)
  refine ⟨(FormFiber.contDiffAt_fderiv_smul_add p.1 q.1 a).1, ?_⟩
  rw [e1, (FormFiber.contDiffAt_fderiv_smul_add p.1 q.1 a).2, ((h.hGNonneg8 n).2.2 a (chartEndo μ c y) _).1, ((h.hGNonneg8 n).2.2 a (fderiv ℝ W y) _).1, p.2, q.2]

theorem deformation_map_linear_bound_of_inputs : ExtendedLaws → DeformationMapLinearBound := fun h n V _ _ _ G Z K r b hb μ μ' h1 h2 => by
  have act : ∀ ν : Z.M → E n →L[ℝ] E n, IsLocallyDbarExact ν → ∀ s x, K.ι (K.endoAction ν s) x = G.endoAction (ν x) (K.ι s x) :=
    fun ν k => (h.K1 n V G Z K ν k).1
  have lin : ∀ ν ν' : Z.M → E n →L[ℝ] E n, IsLocallyDbarExact ν → IsLocallyDbarExact ν' → ∀ a : ℂ, K.endoAction (a • ν + ν') = a • K.endoAction ν + K.endoAction ν' :=
    fun ν ν' hNu hRightArg a => (h.PointwiseActionOperators n V G Z K).2.1 _ _ fun s x => by
      have e : G.endoAction (a • ν x + ν' x) (K.ι s x) = a • G.endoAction (ν x) (K.ι s x) + G.endoAction (ν' x) (K.ι s x) :=
        congrArg (fun T : V →L[ℂ] V => T (K.ι s x)) (FormFiber.map_smul_add G h.hGNonneg8 a (ν x) (ν' x))
      show K.ι (a • K.endoAction ν s + K.endoAction ν' s) x = G.endoAction (a • ν x + ν' x) (K.ι s x)
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, act ν hNu, act ν' hRightArg]
  obtain ⟨-, -, -, -, -, -, -, -, hCompat, hDense, -⟩ := h.filtrationModule K.S K.P ((h.modelsExist n V G Z).2 K).1 r b hb
  refine ⟨fun a => ⟨FormFiber.is_locally_dbar_exact_add_smul h.toChartAnalysisLaws Z h1 h2 a, lin μ μ' h1 h2 a⟩, fun hInput => ?_, fun c c0 hc => ?_⟩
  · rw [FormFiber.sub_eq_neg_one_smul_add] at hInput
    have := (hDense K.P.halfDifferentialMinusCommutator (by simp)).2.1 _ ((h.K1 n V G Z K _ (FormFiber.is_locally_dbar_exact_add_smul h.toChartAnalysisLaws Z h2 h1 (-1))).2.2.2.2.2 hInput)
    rw [lin μ' μ h2 h1, map_add, map_smul, neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · have n0 : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) c0
    have hOpNormLe : ‖K.endoAction μ‖ ≤ n * c := ContinuousLinearMap.opNorm_le_bound _ n0 fun s =>
      (h.PointwiseNormEstimates n V G Z K).2.1 s _ _ n0 fun x => by
        obtain ⟨d0, de, -⟩ := (h.hGNonneg8 n).2.1 _ (Z.pos x)
        unfold norm2
        rw [act μ h1]
        exact FormFiber.sqrt_div_re_le d0 de n0 (h.Inputs4 n V G (Z.g x) (μ x) c (Z.pos x) (hc x) (K.ι s x))
    have e := ((h.M0 r).2 (selfOpMatrix b (K.endoAction μ)) 1).2.2.2.1
    rw [Matrix.mul_one] at e
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => ((n : ℝ) * c) ^ 2) fun j _ => (hCompat _ _).trans ?_).trans (by simp)
    have e1 : normSq2 (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := FormFiber.sum_norm_sq_one_col j
    rw [e1, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hOpNormLe 2

end ProjectiveVarieties2.OperatorModel
