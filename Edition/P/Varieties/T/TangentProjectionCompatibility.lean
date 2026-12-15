/- Reading edition
Relates tangent projections along immersions under analytic reparametrization and
rescaling, shows normal corrections stay in the ideal cone tangent space, and assembles
these into a compatibility statement.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.F.FubiniStudyFormAndPullbackMetric
import P.Varieties.P.ProjectiveTangentTransport
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace TangentProjectionCompatibility
variable {m n N : ℕ} {J : Type}

theorem transport_formula {p₁ : E n → E N} (Y₁ : E n → E N) {τ : E m → E n} {s : E m → ℂ} {q : E m → E N} {y : E m} (t : E m) (V : E N)
    (i : IsConeImmersionAt p₁ (τ y)) (hTauAnalytic : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p₁ (τ z)) :
    tangentProjection2 p₁ (fun _ => (s y)⁻¹ • V - Y₁ (τ y)) (τ y) =
      tangentProjection2 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) - fderiv ℝ τ y (-t) + -tangentProjection2 p₁ Y₁ (τ y) := by
  have d2 := as.differentiableAt.hasFDerivAt.fun_smul
    (i.1.differentiableAt.hasFDerivAt.comp y hTauAnalytic.differentiableAt.hasFDerivAt)
  have d : fderiv ℂ q y t = s y • fderiv ℂ p₁ (τ y) (fderiv ℂ τ y t) + fderiv ℂ s y t • p₁ (τ y) :=
    congrArg (· t) (d2.congr_of_eventuallyEq (e.mono fun _ h => h.2)).fderiv
  have s0 := e.self_of_nhds.1
  have r : fderiv ℝ τ y (-t) = fderiv ℂ τ y (-t) :=
    congrArg (· (-t)) (hTauAnalytic.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [r]
  refine (twistOp.projection_eq_iff_orthogonal i _ _).2 fun u => ?_
  have h1 := (twistOp.projection_eq_iff_orthogonal i (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) _).1 rfl u
  have h2 := (twistOp.projection_eq_iff_orthogonal i Y₁ _).1 rfl u
  have h3 := twistOp.hom_coeff_apply_base_eq_zero (twistOp.gram_self_pos (twistOp.nz i)).ne' (fderiv ℂ p₁ (τ y) u)
  generalize tangentProjection2 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) = a at h1 ⊢
  generalize tangentProjection2 p₁ Y₁ (τ y) = b at h2 ⊢
  have e1 : (s y)⁻¹ • V - Y₁ (τ y) - fderiv ℂ p₁ (τ y) (a - fderiv ℂ τ y (-t) + -b) =
      ((s y)⁻¹ • (V - fderiv ℂ q y t) - fderiv ℂ p₁ (τ y) a) + ((-1 : ℂ) • (Y₁ (τ y) - fderiv ℂ p₁ (τ y) b) +
        ((s y)⁻¹ * fderiv ℂ s y t) • p₁ (τ y)) := by
    rw [d]
    simp only [map_add, map_sub, map_neg, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, neg_smul]
    abel
  change twistOp.quotientDerivFunctional (p₁ (τ y)) (p₁ (τ y)) (fderiv ℂ p₁ (τ y) u) _ = 0 at h1 h2 ⊢
  rw [e1, map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero]

theorem orthogonalDeformationLift_of_tangent {G ξ : J → ComplexPolynomial N} {p Y : E n → E N} {y : E n} (i : IsConeImmersionAt p y) (c : p y ∈ vanishingLocus2 G)
    (sp : ∀ w, dirDerivAt G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u)
    (e : ∀ j, dirDerivAt G (p y) (Y y) j + eval (p y) (ξ j) = 0) : isOrthogonalDeformationLift G ξ (p y) (Y y - fderiv ℂ p y (tangentProjection2 p Y y)) := by
  refine ⟨c, fun j => ?_, fun w h => ?_⟩
  · have h := congrFun ((sp (fderiv ℂ p y (tangentProjection2 p Y y))).2 ⟨0, _, by rw [zero_smul, zero_add]⟩) j
    have e := e j
    simp only [dirDerivAt, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at h e ⊢
    rw [h, sub_zero, e]
  · obtain ⟨a, u, rfl⟩ := (sp w).1 h
    have h := twistOp.fderiv_transition_inv_comp one_ne_zero c.1 (Y y - fderiv ℂ p y (tangentProjection2 p Y y)) (fderiv ℂ p y u) 0 a
    rw [one_smul, one_smul, one_smul, zero_smul, add_zero, add_comm] at h
    exact h.trans ((twistOp.projection_eq_iff_orthogonal i Y _).1 rfl u)

theorem fderiv_sub_reparam {k N' : ℕ} {Ψ : E N' × E k → E N} {p : E m → E N'} {y : E m} {b : E k} (a : AnalyticAt ℂ Ψ (p y, b))
    (ap : AnalyticAt ℂ p y) (Y : E N') (v : E k) (t : E m) : fderiv ℂ Ψ (p y, b) (Y - fderiv ℂ p y t, v) =
      fderiv ℂ Ψ (p y, b) (Y, v) - fderiv ℂ (fun z => Ψ (p z, b)) y t := by
  have d : HasFDerivAt (fun z => Ψ (p z, b)) _ y := HasFDerivAt.comp y (g := Ψ) (f := fun z => (p z, b))
    a.differentiableAt.hasFDerivAt (ap.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const b y))
  rw [d.fderiv, ContinuousLinearMap.comp_apply, ← map_sub]
  congr 1
  simp

end TangentProjectionCompatibility

open TangentProjectionCompatibility in
theorem tangent_projection_assembly : ProjectiveGeometryInputs → pushedPointsAnalytic → pushedWitnessExists → UniformBoundLaw := by
  intro o pa hNormEndpoints σ J J' _ _ p U G G' P hc G₁ g f₁ hAlgCoord hg y hIsTypeUnit Z ε X ε₁ ψ v μ ν pj hLocal mp hPsi hμ hν
  obtain ⟨w, hw⟩ := hNormEndpoints σ J J' p U G G' P hc G₁ g f₁ hAlgCoord hg y hIsTypeUnit Z ε X ε₁ ψ v μ ν pj hLocal mp hPsi hμ hν
  have pa := pa σ J J' p U G G' P hc G₁ g f₁ hAlgCoord hg y hIsTypeUnit
  refine ⟨((o.cellDecomposition.1 _ _ _ _ _ _ X ε₁ hLocal).2.2 ν hν).1, w, fun z => ?_⟩
  obtain ⟨c, p₀, Y, hY⟩ : ∃ (c : ComplexChart (σ.r * σ.n) Z.M), ∃ p₀ Y, Loc (G' y) (isVector_sum_elim σ.d' G' y v) ε c p₀ Y z := by
    obtain ⟨p₀, hp⟩ := (pj.holomorphic _).1 (Z.holomorphic z) z (mem_chart_source _ z)
    exact ⟨_, p₀, hμ.2.1 _ p₀ z (Z.holomorphic z) hp⟩
  refine ⟨c, _, hμ.2.2 c p₀ Y z hY, fun i => ?_⟩
  obtain ⟨c', p₁, Y₁, hLoc⟩ : ∃ (c' : ComplexChart σ.n X.M), ∃ p₁ Y₁, Loc (G₁ y) (isVector_sum_elim σ.d G₁ y v) ε₁ c' p₁ Y₁ (ψ i z) := by
    obtain ⟨p₁, hp⟩ := (hLocal.holomorphic _).1 (X.holomorphic (ψ i z)) _ (mem_chart_source _ _)
    exact ⟨_, p₁, hν.2.1 _ p₁ _ (X.holomorphic _) hp⟩
  refine ⟨c', _, hν.2.2 c' p₁ Y₁ _ hLoc, ?_⟩
  have hp := hY.2.1
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) ((P y).h β) ≠ 0 :=
    ((hc.patch y hIsTypeUnit).periodPoints2 ℂ (RingHom.id ℂ) (p₀ (c z)) ((o.ConeTangentCriterion _ _ _ _).1.2 h0.2.1)).1
  have hTransitionEq : chartTransitionMap (ψ i) c c' (c z) = c' (ψ i z) := congrArg (fun x => c' (ψ i x)) (c.left_inv hp.1)
  have hTendsto : Tendsto (fun y' => ψ i (c.symm y')) (𝓝 (c z)) (𝓝 (ψ i z)) :=
    (hPsi i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
  have hContAt : ContinuousAt (chartTransitionMap (ψ i) c c') (c z) := by
    rw [ContinuousAt, hTransitionEq]
    exact (c'.continuousAt hLoc.2.1.1).tendsto.comp hTendsto
  have hEvalNeEventually : ∀ᶠ y' in 𝓝 (c z), eval (p₀ y') ((P y).h β) ≠ 0 :=
    (ContinuousAt.comp (g := fun x => eval x ((P y).h β)) (MvPolynomial.continuous_eval _).continuousAt
      h0.1.1.continuousAt).eventually_ne hβ
  have e1 := hTendsto.eventually (ProjectiveTangentTransport.loc_eventually hLoc)
  have hPa := pa _ h0.2.1 β i hβ
  have a0 : AnalyticAt ℂ (fun y' => (p₀ y', y)) (c z) := h0.1.1.prod analyticAt_const
  have hPushAnalytic : AnalyticAt ℂ (fun y' => push P g β i (p₀ y', y)) (c z) :=
    AnalyticAt.comp (g := push P g β i) (f := fun y' => (p₀ y', y)) hPa.1 a0
  have im : IsConeImmersionAt p₁ (chartTransitionMap (ψ i) c c' (c z)) := by
    rw [hTransitionEq]
    exact hLoc.2.1.2.self_of_nhds.1
  obtain ⟨hTauAnalytic, s, as, hSEq⟩ := (o.AnalyticLiftCriterion _ _ _ p₁ _ _ _ im hPushAnalytic).1 hContAt hPa.2.1.1 (by
    filter_upwards [hp.2, hEvalNeEventually, e1] with y' a b l
    have r := l.2.1.2.self_of_nhds.2.2.1
    rw [c'.left_inv l.2.1.1] at r
    exact (mp _ a.2.1 β _ i b a.2.2.1.symm).symm.trans r.symm)
  have hFderivAnalytic : AnalyticAt ℂ (fun y' => fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v)) (c z) :=
    (ContDiffAt.clm_apply (n := ω) (AnalyticAt.comp (g := fderiv ℂ (push P g β i)) (f := fun y' => (p₀ y', y))
      hPa.1.fderiv a0).contDiffAt (hY.2.2.1.prod (analyticAt_const (v := v))).contDiffAt).analyticAt
  have hY1Analytic : AnalyticAt ℂ (fun y' => Y₁ (chartTransitionMap (ψ i) c c' y')) (c z) :=
    AnalyticAt.comp (g := Y₁) (by rw [hTransitionEq]; exact hLoc.2.2.1) hTauAnalytic
  have hDiffAnalytic : AnalyticAt ℂ (fun y' => (s y')⁻¹ • fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v) -
      Y₁ (chartTransitionMap (ψ i) c c' y')) (c z) := ((as.inv hSEq.self_of_nhds.1).smul hFderivAnalytic).sub hY1Analytic
  have hLift := (o.AnalyticLiftCriterion _ _ _ p₁ _ _ _ im hDiffAnalytic).2 hTauAnalytic (by
    filter_upwards [hp.2, hEvalNeEventually, e1, hSEq, hY.2.2.2] with y' a b l e r
    have t := ((pa _ a.2.1 β i b).2.2 v _ r).1
    rw [e.2] at t
    exact (l.2.1.2.self_of_nhds.2.2.2 _).1 (ProjectiveTangentTransport.defect_sub_scaled_eq_zero hLocal.form hν.1 e.1 l.2.2.2.self_of_nhds t))
  refine (hLift.congr ?_).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hp.2, hEvalNeEventually, e1, hSEq.eventually_nhds, hY.2.2.2, hTauAnalytic.eventually_analyticAt, as.eventually_analyticAt]
    with y' a b l e r hTauAnalytic as
  have t := hw (c.symm y') i (p₀ y') _ β c' p₁ (s y') a.2.2.1.symm (orthogonalDeformationLift_of_tangent a.1 a.2.1 a.2.2.2 r) b l.1 l.2.1 e.self_of_nhds.2
  rw [fderiv_sub_reparam (pa _ a.2.1 β i b).1 a.1.1] at t
  refine (transport_formula (τ := chartTransitionMap (ψ i) c c') Y₁ (tangentProjection2 p₀ Y y') _ l.2.1.2.self_of_nhds.1 hTauAnalytic as e).trans ?_
  exact congrArg (fun u => u - fderiv ℝ (chartTransitionMap (ψ i) c c') y' (-tangentProjection2 p₀ Y y') + -tangentProjection2 p₁ Y₁ (chartTransitionMap (ψ i) c c' y')) t.symm

end ProjectiveVarieties2.OperatorModel
