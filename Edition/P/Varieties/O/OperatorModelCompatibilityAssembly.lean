/- Reading edition
Combines chart localization, function value bounds, endomorphism representations,
partitions of unity, norm scaling invariance and pointwise estimates to prove
compatibility of the operator model with charts.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.P.PointwiseActionOperators

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

theorem operator_model_compatible_of_inputs : BaseLaws2 → HolomorphicChartLaws → BundleChartLaws → endomorphismFieldRepresentation → partitionOfUnityExists → PointwiseNormLaws → SectionNormLaws → operatorModelCompatibility := by
  intro L D1 D2 hThetaBounds _ CompactUniformBounds hCompat n V _ _ _ G Z K
  obtain ⟨-, r2, hImageEq, -⟩ := D2 n V G Z
  obtain ⟨t1, t2, hAdSumZero, hZilberPink, -⟩ := hThetaBounds n V G Z
  have hs : ∀ x : Z.M, IsOrientedSmoothChart (chartAt (E n) x) := fun x => ((D1 n Z).1 _ (Z.holomorphic x)).1
  have hRepProp : ∀ s, IsLocallySmoothRep (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have hTorsionAct : ∀ a, IsLocallySmoothRep (G.chartOperator a) → K.IntertwinesPointwise (K.liftOperator a) a := fun a h => by
    obtain ⟨ε, e0, b⟩ := PointwiseActionOperators.hCompact2 (f := fun u : Z.M → V => norm2 G Z fun x => a x (u x)) (g := norm2 G Z) (fun _ _ => Real.sqrt_nonneg _) fun x₀ => by
      obtain ⟨A, m, s, k⟩ := local_compact_nhds (chart_target_mem_nhds (E n) x₀)
      obtain ⟨C, C0, hC⟩ := (CompactUniformBounds n V G Z).2 _ A (hs x₀) k s
      obtain ⟨B, hB⟩ := k.exists_bound_of_continuousOn (f := G.chartOperator a (chartAt (E n) x₀)) fun y w =>
        (((t2 _ (hs x₀) y (s w)).1 a).1 h).continuousAt.continuousWithinAt
      refine ⟨C * (B * C), ?_⟩
      filter_upwards [chart_source_mem_nhds (E n) x₀, ((chartAt (E n) x₀).continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds m] with x w v u
      have h1 := ((hC _ v).1 fun x => a x (u x)).2
      have h2 := ((hC _ v).1 u).1
      rw [(chartAt (E n) x₀).left_inv w] at h1 h2
      rw [((t2 _ (hs x₀) _ (s v)).1 a).2.1 u] at h1
      rw [mul_assoc, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hB _ v) h2) C0.le)
    exact PointwiseActionOperators.constraintOp_spec (PointwiseActionOperators.mk (fun s => r2 _ (PointwiseActionOperators.ev (fun c y => G.chartOperator a c y (G.rep (K.ι s) c y)) hs fun c w y m =>
      ⟨PointwiseActionOperators.contDiffAt_apply2 (((t2 c w y m).1 a).1 h) ((hImageEq _ (hRepProp s)).2 c w y m).1, ((t2 c w y m).1 a).2.1 _⟩)) fun s s' e => (hCompat n V G Z K).2.1 s s' ε e0 fun x => by rw [e]; exact b _ x)
  have hNOrth := hZilberPink (fun _ => G.N) (by simp)
  have hLOrth := hZilberPink (fun x => G.L (Z.g x)) (by simp)
  have hLambdaOrth := hZilberPink (fun x => G.Λ (Z.g x)) (by simp)
  have hNAction : K.IntertwinesPointwise K.P.N fun _ => G.N := hTorsionAct _ hNOrth
  have hTAction : K.IntertwinesPointwise K.P.T fun x => G.T (Z.g x) := PointwiseActionOperators.add hNAction (PointwiseActionOperators.smul I (PointwiseActionOperators.sub2 (hTorsionAct _ hLOrth) (hTorsionAct _ hLambdaOrth)))
  have hSigmaAction : K.IntertwinesPointwise K.P.σ fun x => G.σ (Z.g x) := PointwiseActionOperators.compatibleTorsionAction_signMatrix hTAction
  refine ⟨hTorsionAct, fun X a h => PointwiseActionOperators.compatibleTorsionAction_unique (PointwiseActionOperators.constraintOp_spec ⟨X, h⟩) h, fun u h => ?_, fun y m => ?_, hSigmaAction, hTAction, fun X a f => PointwiseActionOperators.compatibleTorsionAction_aeval f, fun s s' => ?_, fun c s w y m => ?_⟩
  · rw [SectionHilbertModel.liftValue, dif_pos ((K.range u).2 h)]
    exact ((K.range u).2 h).choose_spec
  · induction m using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with rfl | rfl | rfl
      exacts [⟨_, hNOrth, hNAction⟩, ⟨_, hLOrth, hTorsionAct _ hLOrth⟩, ⟨_, hLambdaOrth, hTorsionAct _ hLambdaOrth⟩]
    | algebraMap r => exact ⟨_, t1 _ (PointwiseActionOperators.ev (fun _ _ => r • 1) hs fun c w y m => ⟨contDiffAt_const, by rw [PointwiseActionOperators.chartOperator_smul, (t2 c w y m).2.1]⟩), PointwiseActionOperators.compatibleTorsionAction_algebraMap r⟩
    | add x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, hbSpec19, hbMem22⟩ := v
      exact ⟨_, t1 _ (PointwiseActionOperators.ev (fun c y => G.chartOperator a c y + G.chartOperator b c y) hs fun c w y m => ⟨(((t2 c w y m).1 a).1 a1).add (((t2 c w y m).1 b).1 hbSpec19), PointwiseActionOperators.chartOperator_add c y⟩), PointwiseActionOperators.add a2 hbMem22⟩
    | mul x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, hbSpec19, hbMem22⟩ := v
      exact ⟨_, t1 _ (PointwiseActionOperators.ev (fun c y => G.chartOperator a c y * G.chartOperator b c y) hs fun c w y m =>
        ⟨PointwiseActionOperators.contDiffAt_mul (((t2 c w y m).1 a).1 a1) (((t2 c w y m).1 b).1 hbSpec19), ((t2 c w y m).1 a).2.2 b⟩), PointwiseActionOperators.mul a2 hbMem22⟩
  · refine (K.inner s _).trans (congrArg _ (funext fun x => ?_))
    rw [hSigmaAction s' x]
    exact congrArg (fun v => G.q (K.ι s x) v / _) (DFunLike.congr_fun ((L.A1 _ n (G.T (Z.g x))).2.2.1 (L.hodgeSign n V G _ (Z.pos x)).1).2.2.2.2.1 (K.ι s' x))
  · have w' := ((D1 n Z).1 c w).1
    have d : ∀ t, G.rep (K.ι (K.d t)) c y = G.fullOperator (G.rep (K.ι t) c) y := fun t => by rw [K.d_eq, ((hImageEq _ (hRepProp t)).2 c w' y m).2]
    have e : ∀ t, ∀ z ∈ c.target, G.rep (K.ι (K.P.N t)) c z = G.N (G.rep (K.ι t) c z) := fun t z k => by
      rw [funext (hNAction t), ((t2 c w' z k).1 fun _ => G.N).2.1, (hAdSumZero c w z k).2.2.1]
    refine PointwiseActionOperators.rep_decomposition c s y (d s) ?_
    rw [e _ y m, d, d]
    exact PointwiseActionOperators.N_fullOperator_sub (fun j => ((L.contractionIds n V G).2.2.2.2.2.2.1 j).imp id And.left) (((hImageEq _ (hRepProp s)).2 c w' y m).1.differentiableAt (by simp))
      (mem_of_superset (c.open_target.mem_nhds m) (e s))

end ProjectiveVarieties2.OperatorModel
