/- Reading edition
Proves that a bounded operator vanishing near a point on a differentiable function also
kills its antiholomorphic coordinate derivative there, among regularity and approximation
lemmas for sections.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.C.CompletionLimitsAndIntegralBounds

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory Polynomial
open UniformSpace hiding ball
open scoped ContDiff InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace Localization4
section loc
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem dbar_partial_sub {f g : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) (k : Fin n) : antiholomorphicPartial k (fun z => f z - g z) y = antiholomorphicPartial k f y - antiholomorphicPartial k g y := by
  rw [antiholomorphicPartial, antiholomorphicPartial, antiholomorphicPartial, fderiv_fun_sub p q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
  module
theorem apply_delBarCoord_eq_zero_of_eventually (B : V →L[ℂ] V) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, B (f x) = 0) (k : Fin n) : B (antiholomorphicPartial k f y) = 0 := by
  have e : ∀ v, B (fderiv ℝ f y v) = 0 := map_fderiv_eq_zero_of_eventually B p z
  rw [antiholomorphicPartial, map_smul, map_add, map_smul, e, e, smul_zero, add_zero, smul_zero]
variable [FiniteDimensional ℂ V] {G : FormFiberModel n V}
theorem isActiveSlot (hContraction : ContractionIdentities) (k l : Fin n) (v : V) : G.b l (G.b' k v) + G.b' k (G.b l v) = if l = k then v else 0 := by
  have h := DFunLike.congr_fun ((hContraction n V G).1 (conjForm (coordProj2 l)) (Pi.single k 1)).2.1 v
  have e : (1 / 2 : ℂ) * (conjForm (coordProj2 l) (Pi.single k 1 : E n) + I * conjForm (coordProj2 l) (I • (Pi.single k 1 : E n))) = if l = k then 1 else 0 := by
    show (1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single k 1 : E n) l) + I * starRingEnd ℂ (I * (Pi.single k 1 : E n) l)) = _
    rw [Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I, mul_neg, I_mul_I]
      norm_num
    · rw [mul_zero, map_zero, mul_zero, add_zero, mul_zero]
  rw [e] at h
  refine h.trans ?_
  show (if l = k then (1 : ℂ) else 0) • v = _
  rw [ite_smul, one_smul, zero_smul]
theorem b_component_reduce_eq_dbar_partial (hContraction : ContractionIdentities) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, ∀ j, G.b' j (f x) = 0) (k : Fin n) : G.b' k (G.zerothOrderOp f y) = antiholomorphicPartial k f y := by
  have e : ∀ l, G.b' k (G.b l (antiholomorphicPartial l f y)) = if l = k then antiholomorphicPartial l f y else 0 := fun l => by
    have := isActiveSlot (G := G) hContraction k l (antiholomorphicPartial l f y)
    rwa [apply_delBarCoord_eq_zero_of_eventually (G.b' k) p (z.mono fun _ h => h k), map_zero, zero_add] at this
  rw [FormFiberModel.zerothOrderOp, map_sum, Finset.sum_congr rfl fun l _ => e l, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
variable {Z : KahlerManifold n} (K : SectionHilbertModel G Z)
def evalAt6 (x : Z.M) : K.S →ₗ[ℂ] V := LinearMap.proj (R := ℂ) (φ := fun _ => V) x ∘ₗ K.ι
def chartEvalMap (c : ComplexChart n Z.M) (y : E n) : K.S →ₗ[ℂ] V := (G.Γ (toP c y) : V →ₗ[ℂ] V) ∘ₗ evalAt6 K (c.symm y)
variable (H : ExtendedLaws)
include H
theorem act2 (s : K.S) : K.ι (K.P.N s) = (fun x => G.N (K.ι s x)) ∧ K.ι (K.P.h s) = fun x => G.h (K.ι s x) :=
  ⟨funext ((H.PointwiseActionOperators n V G Z K).1 (fun _ => G.N) ((H.auxInput10 n V G Z).2.2.2.1 _ List.mem_cons_self) s),
    funext ((H.PointwiseActionOperators n V G Z K).1 (fun _ => G.h) ((H.auxInput10 n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) s)⟩
theorem contDiffAt_rep (s : K.S) {c : ComplexChart n Z.M} (h : IsHolomorphicChart c) {y : E n} (m : y ∈ c.target) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c h).1 y m).1
theorem b_component_projector_rep_zero (s : K.S) {c : ComplexChart n Z.M} (h : IsHolomorphicChart c) {y : E n} (m : y ∈ c.target) (j : Fin n) : G.b' j (G.rep (K.ι (prob n 0 (K.P.N - K.P.h) s)) c y) = 0 := by
  obtain ⟨d1, -, d2, -⟩ := (H.auxInput10 n V G Z).2.1 c ((H.D1 n Z).1 c h).1 y m
  have d3 := ((H.auxInput10 n V G Z).2.2.1 c h y m).2.2.1
  have e : G.rep (K.ι (prob n 0 (K.P.N - K.P.h) s)) c y = prob n 0 (G.N - G.h) (G.rep (K.ι s) c y) := (aeval_intertwine_apply (chartEvalMap K c y) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => by
    have a1 : G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) := by rw [(act2 K H s).1, (d1 fun _ => G.N).2.1 (K.ι s), d3]
    have a2 : G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by rw [(act2 K H s).2, (d1 fun _ => G.h).2.1 (K.ι s), d2]
    exact (map_sub (chartEvalMap K c y) (K.P.N s) (K.P.h s)).trans (congrArg₂ (· - ·) a1 a2 :)) (Lagrange.basis (Finset.range (n + 1)) (sl2Weight n) 0) s :)
  rw [e]
  refine ((H.ComplexStructure2 n V G).2.2.1 _).1 ?_ j
  have := ((H.A1 _ n (G.N - G.h)).2.2.1 (H.ComplexStructure2 n V G).1).1 0 0
  rw [if_pos rfl] at this
  exact (DFunLike.congr_fun this (G.rep (K.ι s) c y) :)
theorem shift (s : K.S) : K.P.halfDifferentialMinusCommutator (prob n 0 (K.P.N - K.P.h) s) = prob n 1 (K.P.N - K.P.h) (K.P.halfDifferentialMinusCommutator s) := by
  obtain ⟨-, -, -, -, -, -, -, -, hSmooth19, -, hEstimate58, -⟩ := H.kaehlerIds K.S K.P ((H.modelsExist n V G Z).2 K).1.1
  have g : HasSl2Weights n (toEnd3 (K.P.N - K.P.h)) := (aeval_toLinearMap_eq _ _).trans (LinearMap.ext fun s => K.inj (funext fun x => by
    have := aeval_intertwine_apply (evalAt6 K x) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => (map_sub (evalAt6 K x) (K.P.N s) (K.P.h s)).trans
      (congrArg₂ (· - ·) (congrFun (act2 K H s).1 x) (congrFun (act2 K H s).2 x) :)) (Lagrange.nodal (Finset.range (n + 1)) (sl2Weight n)) s
    rw [show aeval (G.N - G.h) (Lagrange.nodal (Finset.range (n + 1)) (sl2Weight n)) = 0 from (H.ComplexStructure2 n V G).1] at this
    exact this.trans (congrFun (map_zero K.ι) x).symm))
  have w : IsAdEigenvector (toEnd3 (K.P.N - K.P.h)) K.P.halfDifferentialMinusCommutator (-2) := by
    show (toEnd3 K.P.N - toEnd3 K.P.h) * K.P.halfDifferentialMinusCommutator - K.P.halfDifferentialMinusCommutator * (toEnd3 K.P.N - toEnd3 K.P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, show toEnd3 K.P.N * K.P.halfDifferentialMinusCommutator - K.P.halfDifferentialMinusCommutator * toEnd3 K.P.N = _ from hSmooth19, show toEnd3 K.P.h * K.P.halfDifferentialMinusCommutator - K.P.halfDifferentialMinusCommutator * toEnd3 K.P.h = _ from hEstimate58, ← sub_smul]
    exact congrArg (· • K.P.halfDifferentialMinusCommutator) (by norm_num : (-1 - 1 : ℂ) = -2)
  have := ((((H.A1 _ n _).2.2.1 g).2.2.2.2.2.2.1 _ w).2.1 0).symm
  rw [prob, prob, aeval_toLinearMap_eq, aeval_toLinearMap_eq] at this
  exact (DFunLike.congr_fun this s :)
theorem local_l2_approximation_of_cauchy {t : ℕ → K.S} {a : K.S} (h1 : Tendsto (fun p : ℕ × ℕ => t p.1 - t p.2) atTop (𝓝 0)) (h2 : Tendsto (fun j => K.P.halfDifferentialMinusCommutator (t j) - a) atTop (𝓝 0))
    {c : ComplexChart n Z.M} (h : IsHolomorphicChart c) (ty : ∀ j, ∀ y ∈ c.target, ∀ k, G.b' k (G.rep (K.ι (t j)) c y) = 0) {y₀ : E n} (m : y₀ ∈ c.target) {f : E n → V}
    (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.zerothOrderOp f y = G.rep (K.ι a) c y) :
    ∃ (U : Set (E n)) (F : E n → V), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ c.target ∧ ContDiffOn ℝ ∞ F U ∧ (∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U) ∧
      Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0) := by
  have ht : ∀ᶠ y in 𝓝 y₀, y ∈ c.target := c.open_target.mem_nhds m
  obtain ⟨r, hrPos, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and ht)
  obtain ⟨R, rfl⟩ : ∃ R, r = 3 * R := ⟨r / 3, by ring⟩
  have hRPos : 0 < R := by linarith
  have s2 : closedBall y₀ (2 * R) ⊆ ball y₀ (3 * R) := closedBall_subset_ball (by linarith)
  have s1 : ball y₀ R ⊆ closedBall y₀ (2 * R) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨C, -, hC⟩ := (H.PointwiseNormEstimates n V G Z K).2.2.1 c _ ((H.D1 n Z).1 c h).1 (isCompact_closedBall y₀ (2 * R)) fun y u => (hr _ (s2 u)).2
  have hIntBound : ∀ (s : K.S) (g : E n → V) (M : ℝ), (∀ y ∈ ball y₀ (2 * R), ‖g y‖ ≤ M * ‖G.rep (K.ι s) c y‖) → ∫ y in ball y₀ (2 * R), ‖g y‖ ^ 2 ≤ M ^ 2 * C * ‖s‖ ^ 2 := fun s g M l => by
    have co : ContinuousOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := fun y u => ((contDiffAt_rep K H s h (hr _ (s2 u)).2).continuousAt.norm.pow 2).continuousWithinAt
    have i : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := co.integrableOn_compact (isCompact_closedBall _ _)
    rw [mul_assoc]
    exact (mono measurableSet_ball (i.mono_set ball_subset_closedBall) l).trans (mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set i (.of_forall fun _ => sq_nonneg _) ball_subset_closedBall.eventuallyLE).trans (hC s).1) (sq_nonneg M))
  have cd : ∀ j, ∀ y ∈ ball y₀ (3 * R), ContDiffAt ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - f y) y := fun j y u => (contDiffAt_rep K H _ h (hr _ u).2).sub (hr _ u).1.1
  obtain ⟨w, hSmooth19, hEstimate58, M, hMBound⟩ := H.E7 n V y₀ R (fun j y => G.rep (K.ι (t j)) c y - f y) hRPos (fun j y u => (cd j y u).contDiffWithinAt)
    (fun ε e => ((tendsto_const_mul_norm_sq_zero h1 (1 ^ 2 * C)).eventually (eventually_le_nhds e)).mono fun p l => (hIntBound (t p.1 - t p.2) _ 1 fun y _ => by
      rw [one_mul, sub_sub_sub_cancel_right]
      exact (congrArg norm (map_sub (chartEvalMap K c y) (t p.1) (t p.2))).ge).trans l)
    fun k => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => hIntBound (K.P.halfDifferentialMinusCommutator (t j) - a) _ ‖G.b' k‖ fun y u => by
      have u' := s2 (ball_subset_closedBall u)
      have p := (contDiffAt_rep K H (t j) h (hr _ u').2).differentiableAt (by simp)
      have q := (hr _ u').1.1.differentiableAt (by simp)
      have nb : ∀ᶠ x in 𝓝 y, x ∈ ball y₀ (3 * R) := isOpen_ball.mem_nhds u'
      rw [dbar_partial_sub p q, ← b_component_reduce_eq_dbar_partial H.contractionIds p (nb.mono fun x v => ty j x (hr _ v).2), ← b_component_reduce_eq_dbar_partial H.contractionIds q (nb.mono fun x v => (hr _ v).1.2.1), (hr _ u').1.2.2,
        ← ((H.PointwiseActionOperators n V G Z K).2.2.2.2.2.2.2.2 c (t j) h y (hr _ u').2).1, ← map_sub]
      exact ((G.b' k).le_opNorm _).trans_eq (congrArg (‖G.b' k‖ * ‖·‖) (map_sub (chartEvalMap K c y) (K.P.halfDifferentialMinusCommutator (t j)) a).symm)) (tendsto_const_mul_norm_sq_zero h2 _)
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have hwSmooth : ContDiffOn ℝ ∞ w (ball y₀ R) := (H.hEstimate14 (E n) V w _ isOpen_ball hSmooth19).restrict_scalars ℝ
  refine ⟨ball y₀ R, fun y => f y + w y, isOpen_ball, mem_ball_self hRPos, fun y u => (hr _ (s2 (s1 u))).2,
    ContDiffOn.add (fun y u => (hr _ (s2 (s1 u))).1.1.contDiffWithinAt) hwSmooth, fun j => ?_, by simpa only [sub_sub] using hEstimate58⟩
  have co : ContinuousOn (fun y => G.rep (K.ι (t j)) c y - f y) (closedBall y₀ (2 * R)) := fun y u => (cd j y (s2 u)).continuousAt.continuousWithinAt
  simp only [← sub_sub]
  exact integrableOn_norm_sub_sq (isCompact_closedBall _ _) isOpen_ball s1 co hwSmooth.continuousOn hMBound
theorem exists_cutoff_section_sequence {t : ℕ → K.S} {c : ComplexChart n Z.M} (h : IsHolomorphicChart c) {U A : Set (E n)} {F : E n → V} {χ : E n → ℝ} (o : IsOpen U) (s1 : A ⊆ U) (s2 : U ⊆ c.target) (hCutoff : IsTestFunction A χ)
    (d : ContDiffOn ℝ ∞ F U) (i : ∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U)
    (l : Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0)) : ∃ (τ : ℕ → K.S) (s : K.S), Tendsto τ atTop (𝓝 s) ∧
      ∀ j x, K.ι (τ j) x = c.source.indicator (fun x => χ (c x)) x • K.ι (t j) x := by
  have sc := ((H.D1 n Z).1 c h).1
  have hCutoff2 : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → IsTestFunction A fun y => χ y • g y := fun g u =>
    (H.SmoothBump.2 n V A U g hCutoff.1 o s1 u).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) χ hCutoff
  have ex : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → ∃ s, K.ι s = G.ext c fun y => χ y • g y := fun g u =>
    (K.range _).2 ((H.D2 n V G Z).2.2.2 c A _ sc (s1.trans s2) (hCutoff2 g u)).1
  have hDiffSmooth : ∀ j, ContDiffOn ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - F y) U := fun j => ContDiffOn.sub (fun y u => (contDiffAt_rep K H _ h (s2 u)).contDiffWithinAt) d
  obtain ⟨s, hs⟩ := ex F d
  choose τ hτ using fun j => ex _ (hDiffSmooth j)
  obtain ⟨C, -, hC⟩ := (H.PointwiseNormEstimates n V G Z K).2.2.1 c A sc hCutoff.1 (s1.trans s2)
  have z : Tendsto τ atTop (𝓝 0) := squeeze_zero_norm (fun j => (hC (τ j)).2 _ (hCutoff2 _ (hDiffSmooth j)) (hτ j)) (tendsto_cutoff_l2_zero hCutoff.1 o s1 hCutoff.2.1.continuous hCutoff.2.2 i l C)
  refine ⟨fun j => τ j + s, s, by simpa only [zero_add] using z.add_const s, fun j x => ?_⟩
  show K.ι (τ j + s) x = _
  rw [map_add, Pi.add_apply, hτ, hs, FormFiberModel.ext, FormFiberModel.ext]
  by_cases u : x ∈ c.source
  · rw [Set.indicator_of_mem u, Set.indicator_of_mem u, Set.indicator_of_mem u, ← map_add, ← smul_add, sub_add_cancel, ContinuousLinearMap.map_smul_of_tower,
      ← (((H.D2 n V G Z).1 (K.ι (t j)) x).2 c sc u).1]
  · rw [Set.indicator_of_notMem u, Set.indicator_of_notMem u, Set.indicator_of_notMem u, add_zero, zero_smul]
end loc
end Localization4
open Localization4

theorem derived_of_extended_laws : ExtendedLaws → Regular2 := fun H n V _ _ _ G Z K u a ⟨s, l1, hsLim⟩ e1 e2 hl => by
  have t1 : Tendsto (fun j => ((prob n 0 (K.P.N - K.P.h) (s j) : K.S) : Completion K.S)) atTop (𝓝 u) := tendsto_apply_of_completion_fixed _ l1 e1
  have t2 : Tendsto (fun j => K.P.halfDifferentialMinusCommutator (prob n 0 (K.P.N - K.P.h) (s j))) atTop (𝓝 a) := by
    have := ((prob n 1 (K.P.N - K.P.h)).continuous.tendsto a).comp (tendsto_of_tendsto_coe_completion hsLim)
    rw [e2] at this
    exact this.congr fun j => (shift K H (s j)).symm
  choose c f h m hf using hl
  choose U F o m' hLocal49 d i l using fun x => local_l2_approximation_of_cauchy K H (tendsto_sub_of_tendsto_completion t1) (tendsto_sub_nhds_zero_iff.2 t2) (h x) (fun j y v k => b_component_projector_rep_zero K H (s j) (h x) v k) ((c x).map_source (m x)) (hf x)
  obtain ⟨r, x, A, χ, p, q⟩ := H.SmoothBump.1 n Z c U fun x => ⟨h x, m x, (o x).mem_nhds (m' x)⟩
  choose τ w z e using fun k => exists_cutoff_section_sequence K H (h (x k)) (χ := fun y => χ k y ^ 2) (o _) (q k) (hLocal49 _)
    ⟨(p.test k).1, (p.test k).2.1.pow 2, fun y v => (congrArg (· ^ 2) ((p.test k).2.2 y v)).trans (zero_pow two_ne_zero)⟩ (d _) (i _) (l _)
  have hTendsto : Tendsto (fun j => prob n 0 (K.P.N - K.P.h) (s j)) atTop (𝓝 (∑ k, w k)) := (tendsto_finset_sum2 z).congr fun j => K.inj (funext fun y => by
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun k _ => e k j y, ← Finset.sum_smul, p.sum y, one_smul])
  exact ⟨_, tendsto_nhds_unique (((Completion.continuous_coe K.S).tendsto _).comp hTendsto) t1, adjoint_closed_of_tendsto (H.kaehlerIds K.S K.P ((H.modelsExist n V G Z).2 K).1.1).1.adj hTendsto t2⟩
end ProjectiveVarieties2.OperatorModel
