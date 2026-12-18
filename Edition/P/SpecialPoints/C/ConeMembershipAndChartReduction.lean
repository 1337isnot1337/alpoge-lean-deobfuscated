/- Reading edition
Shows each θ-value lies in its proportionality cone, that cones over a datum agree with
cones over its chart, and derives derivative proportionality along analytic deformations
of homogeneous maps.
-/

import P.SpecialPoints.T.TangentSpacesAndCoefficientFamilies
import P.SpecialPoints.H.HomogeneousMapsOnProportionalityCones

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Closure3.right2
open PureShimura2 MvPolynomial PureShimuraBounds2.K Metric Filter Topology
open Siegel2 (NonzeroScalarProportional)
open Transport3 (eval_family_smul image_cone_eq_cone_comp)
variable {B κ μ : Type} {k : ℕ} {a : μ → MvPolynomial κ ℂ}

theorem mem_cone_of_mem {X : Set B} (θ : B → κ → ℂ) {y} (m : y ∈ X) : θ y ∈ natSmulCancels X θ := ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
theorem cone_eq_chart_cone {D : Datum2} (c : FunctionalTranscendence.ThetaCoordinateChange D) (p : Vec2 D.n ℝ → μ → ℂ) : natSmulCancels D.X p = natSmulCancels c.Ω fun v => p (c.pt v) := Set.ext fun _ =>
  ⟨fun ⟨y, m, h⟩ => ⟨c.cd y, (c.bij.2 y m).1, by simpa only [(c.bij.2 y m).2.1] using h⟩, fun ⟨v, m, h⟩ => ⟨_, (c.bij.1 v m).1, h⟩⟩

section
variable [Fintype κ] [Fintype μ] [DecidableEq κ] {N : ℕ} {Ω : Set (Fin N → ℂ)} {θ : (Fin N → ℂ) → κ → ℂ} {γ : ℂ → μ × polynomialGrowthLiftSubring κ k → ℂ}
theorem biquadratic_eval_difference_bounds (hAnalytic2 : DifferentiableOn ℂ θ Ω) (d : DifferentiableOn ℂ γ (ball 0 1)) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) => evalFamily4 (polynomialOfCoeffFamily (γ p.1)) (θ p.2)) (ball 0 1 ×ˢ Ω) := differentiableOn_pi.2 fun m => by
  have e : ∀ (w : polynomialGrowthLiftSubring κ k) (x : κ → ℂ), ∏ i, x i ^ (w i).1 = eval x (∏ i, X i ^ (w i).1) := fun w x => by simp
  simp only [evalFamily4, polynomialOfCoeffFamily, eval_polynomial_of_coeffs]
  refine .fun_sum fun w _ => .mul ((differentiableOn_pi.1 d (m, w)).comp differentiableOn_fst fun _ h => h.1) ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial _).differentiableOn.comp (hAnalytic2.comp differentiableOn_snd fun _ h => h.2)
    fun _ _ => Set.mem_univ _).congr fun p _ => e w _
theorem exists_hasDerivAt_smul_self_at_zero (hDiscLifting : discLiftingCriterion) (hFlatRep : LogDerivativeStatement) (o : IsOpen Ω) (rowSchedule : Bornology.IsBounded Ω) (hAnalytic2 : DifferentiableOn ℂ θ Ω) (directionalDerivative11 : hasAnalyticFiberTransitions Ω θ) (hK6 : 0 < k)
    {Y' : Set (μ → ℂ)} (z : 0 ∉ Y') (d : DifferentiableOn ℂ γ (ball 0 1)) (g : ∀ t ∈ ball (0 : ℂ) 1, Good (natSmulCancels Ω θ) Y' k (polynomialOfCoeffFamily (γ t)))
    (L : hasLocalProjectiveInverse Ω fun v => evalFamily4 (polynomialOfCoeffFamily (γ 0)) (θ v)) {x} (m : x ∈ natSmulCancels Ω θ) :
    ∃ e : ℂ, HasDerivAt (fun t => evalFamily4 (polynomialOfCoeffFamily (γ t)) x) (e • evalFamily4 (polynomialOfCoeffFamily (γ 0)) x) 0 := by
  obtain ⟨v, m, s, s0, rfl⟩ := m
  have hAtZero := g 0 (mem_ball_self one_pos)
  have E := (image_cone_eq_cone_comp hAtZero.hom hK6 Ω θ).symm.trans hAtZero.im
  have im : ∀ t ∈ ball (0 : ℂ) 1, ∀ v ∈ Ω, evalFamily4 (polynomialOfCoeffFamily (γ t)) (θ v) ∈ Y' := fun t u v m => (g t u).im.le ⟨_, mem_cone_of_mem θ m, rfl⟩
  have hAnalyticAux := biquadratic_eval_difference_bounds hAnalytic2 d
  have hThetaMapProp : hasAnalyticFiberTransitions Ω fun v => evalFamily4 (polynomialOfCoeffFamily (γ 0)) (θ v) := fun v m v' m' p => by
    obtain ⟨f, f1, f2, hFRelation⟩ := directionalDerivative11 v m v' m' (hAtZero.inj _ (mem_cone_of_mem θ m) _ (mem_cone_of_mem θ m') p)
    exact ⟨f, f1, f2, fun w o => ⟨(hFRelation w o).1, Transport3.eval_family_preserves_proportionality hAtZero.hom (hFRelation w o).2⟩⟩
  have nz : ∀ v ∈ Ω, evalFamily4 (polynomialOfCoeffFamily (γ 0)) (θ v) ≠ 0 := fun v m q => z (by rw [← q]; exact im 0 (mem_ball_self one_pos) v m)
  obtain ⟨ε, h'⟩ := hFlatRep N μ Ω _ o rowSchedule hAnalyticAux (hDiscLifting N μ Ω _ o L hThetaMapProp) (fun v m => ⟨nz v m, fun t u => E.ge (im t u v m)⟩) v m
  have d0 : DifferentiableAt ℂ (fun t => evalFamily4 (polynomialOfCoeffFamily (γ t)) (θ v)) 0 :=
    (hAnalyticAux.comp (f := fun t : ℂ => (t, v)) (differentiableOn_id.prodMk (differentiableOn_const v)) fun _ u => ⟨u, m⟩).differentiableAt
      (ball_mem_nhds 0 one_pos)
  refine ⟨ε, ?_⟩
  rw [eval_family_smul hAtZero.hom, smul_comm]
  exact ((d0.hasDerivAt.congr_deriv h').const_smul (s ^ k)).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => eval_family_smul (g t u).hom s _)
end

theorem joint_consequence_of_inputs (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (relativeMass : thetaChartInverseConditions) (l1 : homogeneousMapInverseTransfer) (hDiscLifting : discLiftingCriterion) (hFlatRep : LogDerivativeStatement) (arithmetic_action_preserves_curve : nonconstantRatioHasCurve) (growthBound_scale : boundedPointVanishingCriterion) : BoundedHomogeneousRepresentatives := by
  intro D M κ _ θ 𝒯 M0 hModel B μ _ k a₀ hK6 h hAuxBound R b n n' l y y'
  classical
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨hAnalytic2, li, directionalDerivative11⟩ := relativeMass D M κ θ 𝒯 M0 hModel B c
  have hThetaCompatibility : IsAdmissible14 c.Ω (fun v => θ (c.pt v)) fun v => evalFamily4 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, hStep16⟩ := hAuxBound _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => hStep16 _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := l1 _ κ μ c.Ω _ k a₀ c.op.1 hAnalytic2 li hK6 h hThetaCompatibility
  rw [cone_eq_chart_cone c θ] at y
  rw [cone_eq_chart_cone c fun y => evalFamily4 a₀ (θ y)] at y'
  have z : 0 ∉ natSmulCancels c.Ω fun v => evalFamily4 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (hThetaCompatibility v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small arithmetic_action_preserves_curve growthBound_scale b n n' l y y' z g₀ fun γ d g x m =>
    exists_hasDerivAt_smul_self_at_zero hDiscLifting hFlatRep c.op.1 c.op.2.2.1 hAnalytic2.differentiableOn directionalDerivative11 hK6 z d g (L _ (g 0 (mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((cone_eq_chart_cone c θ).le (mem_cone_of_mem θ m))⟩

end PureShimuraBounds2.Closure3.right2
