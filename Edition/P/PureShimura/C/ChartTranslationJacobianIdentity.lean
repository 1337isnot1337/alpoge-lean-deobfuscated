/- Reading edition
Proves that translated chart coordinates are analytic. The Jacobian determinant of the
translation, multiplied by the matrix point factor, equals one.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix Complex Filter Topology HermitianTransfer.B PureShimura2.FunctionalTranscendence PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial PureShimura2.FunctionalTranscendence.MatrixAnalyticity PureShimura2.FunctionalTranscendence.BoundedDomainChart PureShimura2.FunctionalTranscendence.WronskianJacobian
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff)
variable {D : Datum2} (c : ThetaCoordinateChange D) {t : SquareMatrix D.n ℝ} (g : hasFamilySizeWithAdvice D t) {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include g h

theorem analyticAt_chart_translate : AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v := by
  have hLAux := L.domain_automorphism_properties3
  obtain ⟨F, -, hF⟩ := left c
  have hUnitAll : ∀ u, isAutomorphismMatrix D (D.e2 (c.B *ᵥ u)) := fun u => (hLAux D).1 _ (((hLAux D).2.2 _ basePoint_mem).2.1 _ (holoProj_eq_self_of_eigen (adjoint_mulVec_basis_eq_neg_I c u)))
  have ga : ∀ u, isAutomorphismMatrix D (t.map ofReal * D.e2 (c.B *ᵥ u)) := fun u => N.ComplexStructureProjections.mul_mem12 (map_ofReal g.1) (hUnitAll u)
  have tg : ∀ u ∈ c.Ω, movesTo D (t.map ofReal * D.e2 (c.B *ᵥ u)) D.y₀ (t *ᵥ c.pt u) := fun u hu => by
    have tr := (((L.bounded_frobenius_prime_holds D).1 _ basePoint_mem).2 _ (c.bij.1 u hu).1).2.1
    rw [coord_pt_eq_mulVec c hu] at tr
    exact (EntrywiseAnalyticAt.Y.rational_action_mul hLAux basePoint_mem (hUnitAll u) tr (map_ofReal g.1)).1 (movesTo_map_ofReal g (c.bij.1 u hu).1)
  have hAnalytic2 : BoundedEntries (analyticAtSubalgebra v) fun u => t.map ofReal * D.e2 (c.B *ᵥ u) := (BoundedEntries.const _).mul (HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 (ratio_scalar_descends c.B.mulVecLin v)))
  refine ((ratio_scalar_descends F _).comp (EntrywiseAnalyticAt.Y.sigma_equivariant hLAux hbMem basePoint_mem hAnalytic2 ga (tg v h)).2.2).congr ((c.op.1.eventually_mem h).mono fun u hu => ?_)
  show F (D.co D.y₀ (EntrywiseAnalyticAt.Y.chosenPoint D.y₀ (t.map ofReal * D.e2 (c.B *ᵥ u)))) = c.cd (t *ᵥ c.pt u)
  rw [EntrywiseAnalyticAt.Y.chosenPoint_eq hLAux basePoint_mem (ga u) (tg u hu)]
  exact hF _ (g.2 _ (c.bij.1 u hu).1)

theorem matrixPoint_mul_jacobian_det_eq_one : D.idx5 (t.map ofReal) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap).det = 1 := by
  have hc := L.cayley_param_bijection
  have ce := L.lie_domain_chart_structure
  obtain ⟨m1, hM1Spec, -⟩ := c.bij.2 _ (g.2 _ (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (t *ᵥ c.pt v)) v
    (c.hAnalytic2.1 _ m1).differentiableAt.hasFDerivAt
    ((analyticAt_chart_translate c g h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap t.mulVecLin).hasFDerivAt.comp v
        (c.hAnalytic2.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (g.2 _ (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (t *ᵥ c.pt v)) (A *ᵥ w) = t *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have hEigenImpl : ∀ η w, D.complexAdjoint D.y₀ *ᵥ η = I • η →
      bounded_generated_field_properties D (t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = bounded_generated_field_properties D η (c.B *ᵥ w) := fun η w e => by
    have f := eventual_base_mem c hc ce h e
    have p := pair2 c hc ce m1 (u := t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [hM1Spec, Datum2.complexAdjoint, L.complexify_mulVec2, mulVec_mulVec, ← (map_ofReal g.1).2, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w0 (E := (D.complexAdjoint D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) negI_mul_negI
      (ResidueVector D.mem) (shift (adjoint_mulVec_basis_eq_neg_I c v)) (adjoint_mulVec_basis_eq_neg_I c w)
    have z' : ∀ x, bounded_generated_field_properties D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← killingForm_ad_skew, z, map_zero]
    rw [e2, L.complexify_mulVec2, killingForm_mulVec_mulVec, N.ComplexStructureProjections.killing_invariant_of_automorphism (map_ofReal g.1), ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((pair2 c hc ce h f w).symm.trans p)]
    simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := span_bounded_elements_eq_top c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.bracket2 D.y₀ * t.map ofReal * D.e2 (c.B *ᵥ v) * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀))ᵀ * killingMatrix2 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = killingMatrix2 D.L ℂ := matrix_ext_of_dot_mul_vec fun u x => by
    have b : ∀ s w, bounded_generated_field_properties D (D.bracket2 D.y₀ *ᵥ s) (c.B *ᵥ w) = bounded_generated_field_properties D s (c.B *ᵥ w) := fun s w => by
      rw [← killingForm_projector_adjoint, holoProj_eq_self_of_eigen (adjoint_mulVec_basis_eq_neg_I c w)]
    have a := hEigenImpl _ (G *ᵥ x) (adjoint_antiholoProj_eigen D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← killingForm_mulVec_mulVec, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = bounded_generated_field_properties D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, killingForm_projector_adjoint, positive_proj_eq_self_of_eigen_I (adjoint_antiholoProj_eigen D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [Datum2.idx5, coord_pt_eq_mulVec c h]
  exact mul_right_cancel₀ (killing_det_ne_zero D.mem) (this.trans (one_mul _).symm)

omit g h in
theorem chart_translation_jacobian : ChartTranslationJacobian := fun _ c _ g _ h => ⟨analyticAt_chart_translate c g h, by
  rw [mul_comm, ← matrixPoint_mul_jacobian_det_eq_one c g h, LinearMap.det_toMatrix']⟩

end PureShimura2.Z.Lattice5
