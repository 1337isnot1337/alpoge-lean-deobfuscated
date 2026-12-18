/- Reading edition
Shows deformation lifts of homogeneous systems are unique up to scalar shifts, checks that
tangent projections agree across holomorphic charts, and assembles these to prove
existence of pushed witnesses.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.F.FubiniStudyFormAndPullbackMetric
import P.Varieties.P.ProjectiveTangentTransport
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open MvPolynomial (eval)
open SmoothHypersurfaces2
namespace ProjectiveVarieties2.OperatorModel.PushedWitnessConstruction
variable {n N d : ℕ} {J : Type} {G ξ : J → ComplexPolynomial N}

theorem exists_deformation_difference (cl : ProjectiveConeFacts) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {x η η' : E N} {a : ℂ} (a0 : a ≠ 0)
    (q : isOrthogonalDeformationLift G ξ x η) (q' : isOrthogonalDeformationLift G ξ (a • x) η') : ∃ b : ℂ, η' = a • η + b • x := by
  have t := ProjectiveTangentTransport.defect_sub_scaled_eq_zero h h' a0 q.2.1 q'.2.1
  obtain ⟨u, hu⟩ : ∃ u, u = a⁻¹ • η' - η := ⟨_, rfl⟩
  rw [← hu] at t
  have t' : dirDerivAt G x (a • u) = 0 := funext fun j => by
    refine Eq.trans ?_ ((congrArg (a * ·) (congrFun t j)).trans (mul_zero a))
    simp only [dirDerivAt, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  have f := q'.2.2 _ (((((cl N J G x).2.2.2.2 d h q.1).2 a a0).2 _).2 t')
  have e := twistOp.fderiv_transition_inv_comp a0 q.1.1 (a⁻¹ • η') u 0 0
  rw [zero_smul, add_zero, add_zero, smul_inv_smul₀ a0, f] at e
  have z : fubiniStudyForm x u u = 0 := (congrArg (twistOp.quotientDerivFunctional x x u) hu).trans ((map_sub _ _ _).trans (sub_eq_zero.2 (e.symm.trans (q.2.2 u t).symm)))
  obtain ⟨c, hc⟩ := not_forall.1 fun w => (twistOp.det_pos_of_rightInverse q.1.1 w).ne' z
  rw [not_not, hu] at hc
  refine ⟨-(a * c), ?_⟩
  rw [← smul_inv_smul₀ a0 η', eq_add_of_sub_eq (eq_neg_of_add_eq_zero_right hc), smul_add, smul_neg, smul_smul, neg_smul, add_comm]

theorem chart_change_tangent_span (o : ProjectiveGeometryInputs) {X : KahlerManifold n} {ε : X.M → SquareMatrix N} {c c' : ComplexChart n X.M} {p p' : E n → E N} {z : X.M} (hc : IsHolomorphicChart c) (hc' : IsHolomorphicChart c')
    (q : IsRegularProjectiveLiftAt G ε c p z) (q' : IsRegularProjectiveLiftAt G ε c' p' z) {s s' a b : ℂ} {D D' : E N} (s0 : s ≠ 0) (hSPrimeNe : s' ≠ 0)
    (e : s' • p' (c' z) = a • s • p (c z)) (e' : D' = a • D + b • s • p (c z)) :
    fromChartDeriv c' (c' z) (toP c (c z) (tangentProjection2 p (fun _ => s⁻¹ • D) (c z))) = tangentProjection2 p' (fun _ => s'⁻¹ • D') (c' z) := by
  obtain ⟨a1, -, a3, hDerivBound8, -⟩ := o.D1 n X
  obtain ⟨-, t, r, r1, r2⟩ := (o.commutatorTerm2 n N 0 J _ G ε c c' p p' z).2 ((o.commutatorTerm2 n N 0 J _ G ε c c p p z).1 q).1 ((o.commutatorTerm2 n N 0 J _ G ε c' c p' p z).1 q').1
  have k : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv q.1)
  have i := q.2.self_of_nhds.1
  have w := r2.self_of_nhds.2
  rw [c.left_inv q.1] at w
  rw [w, smul_smul, smul_smul] at e
  have e2 := smul_left_injective ℂ (twistOp.nz i) e
  have f := ((o.twistOp n N p (fun _ => s⁻¹ • D) _ i).2.2.2.2.2.2.2 p' (fun _ => s'⁻¹ • D') (c' ∘ c.symm) r (s'⁻¹ * (b * s))
    (by rw [k]; exact q'.2.self_of_nhds.1) t r1 (r2.mono fun _ a => a.2)).2 (by
      rw [e', smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc]
      congr 2
      field_simp
      linear_combination -e2)
  rw [k] at f
  rw [f, (hDerivBound8 c c' (a1 c hc).1 (a1 c' hc').1 z ⟨q.1, q'.1⟩).2.2.2.1]
  exact congrArg (translateWitt c c' (c z)) (DFunLike.congr_fun (a3 c (a1 c hc).1 _ (c.map_source q.1)).2.1 _)
end ProjectiveVarieties2.OperatorModel.PushedWitnessConstruction

namespace ProjectiveVarieties2.OperatorModel
theorem pushed_witness_exists_of_inputs : ProjectiveGeometryInputs → pushedPointsAnalytic → pushedWitnessExists := by
  intro o pa σ J J' _ _ p U G G' P hP G₁ g f₁ ga hg y m Z ε X ε₁ ψ v μ ν i₀ _ _ _ v₀ _
  have A := pa σ J J' p U G G' P hP G₁ g f₁ ga hg y m
  suffices h : ∀ (i : Fin σ.r) (z : Z.M), ∃ w : E σ.n, ∀ x η β (c' : ComplexChart σ.n X.M) p₁ (s : ℂ), ε z = projectorMatrix x →
      isOrthogonalDeformationLift (G' y) (isVector_sum_elim σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → IsHolomorphicChart c' → IsRegularProjectiveLiftAt (G₁ y) ε₁ c' p₁ (ψ i z) →
      push P g β i (x, y) = s • p₁ (c' (ψ i z)) → fromChartDeriv c' (c' (ψ i z)) w =
        tangentProjection2 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z)) by
    choose w hw using h
    exact ⟨w, fun z i => hw i z⟩
  intro i z
  by_contra n
  have n0 := not_exists.1 n 0
  simp only [not_forall] at n0
  obtain ⟨x, η, β, c, q, s, a1, a2, a3, hDerivBound8, hIterAckFive, hIterAckSix, -⟩ := n0
  refine n ⟨toP c (c (ψ i z)) (tangentProjection2 q (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c (ψ i z))),
    fun x' η' β' c' q' s' hScaledNOneLe hTagCapacity hIndexCardLe hConstructionCost hSizeLe hFirstBound => ?_⟩
  obtain ⟨a, a0, rfl⟩ := (((o.ConeTangentCriterion _ _ (G' y) x).2.2.2.1 a2.1.1).2.2 x' hTagCapacity.1.1).1 (a1.symm.trans hScaledNOneLe)
  obtain ⟨b, rfl⟩ := PushedWitnessConstruction.exists_deformation_difference o.ConeTangentCriterion i₀.form v₀.1 a0 a2 hTagCapacity
  obtain ⟨a', b', e, e'⟩ := ((A x a2.1 β i a3).2.2 v η a2.2.1).2 β' a b a0 hIndexCardLe
  rw [hIterAckSix] at e e'
  exact PushedWitnessConstruction.chart_change_tangent_span o hDerivBound8 hConstructionCost hIterAckFive hSizeLe (left_ne_zero_of_smul (hIterAckSix.symm.trans_ne (A x a2.1 β i a3).2.1.1))
    (left_ne_zero_of_smul (hFirstBound.symm.trans_ne (A _ hTagCapacity.1 β' i hIndexCardLe).2.1.1)) (hFirstBound.symm.trans e) e'
end ProjectiveVarieties2.OperatorModel
