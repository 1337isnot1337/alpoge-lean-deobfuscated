/- Reading edition
Proves that domain automorphisms commute with adjoint and projection matrices, that the
projection is idempotent, and that composing charts with automorphisms is holomorphic and
preserves growth-controlled functions.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.W.WronskianJacobianDeterminants
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.Ab
open Matrix Complex Filter Topology HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} (c : ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) {y : Vec2 D.n ℝ} {g : SquareMatrix D.n ℝ} {v : Fin c.N → ℂ}

theorem projection_idempotent2 (h : y ∈ D.X) (x : Vec2 D.n ℂ) : D.pm y *ᵥ D.pm y *ᵥ x = D.pm y *ᵥ x := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_eq_self_of_eigen (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_holoProj_eigen (point2 h) x)
theorem automorphism_comm_adjoint (a : N.isAutomorphismMatrix D g) (y : Vec2 D.n ℝ) : g.map ofReal * D.complexAdjoint y = D.complexAdjoint (g *ᵥ y) * g.map ofReal := by
  have := congrArg ofRealHom.mapMatrix (a.2 y)
  rw [map_mul, map_mul] at this
  rw [Datum2.complexAdjoint, Datum2.complexAdjoint, L.ad_complexify, L.ad_complexify]
  exact this
theorem automorphism_map_of_real (a : N.isAutomorphismMatrix D g) : N.isAutomorphismMatrix D (g.map ofReal) :=
  ⟨(isUnit_iff_isUnit_det _).1 (((isUnit_iff_isUnit_det g).2 a.1).map ofRealHom.mapMatrix), fun x => by
    rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.eq_re_add_I_im2 x, mulVec_add, mulVec_smul, ← L.complexify_mulVec2, ← L.complexify_mulVec2, ad_eq_ad_linear, ad_eq_ad_linear, map_add, map_add, map_smul, map_smul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg₂ (· + I • ·) (automorphism_comm_adjoint a _) (automorphism_comm_adjoint a _)⟩
theorem automorphism_comm_projection (a : N.isAutomorphismMatrix D g) (y : Vec2 D.n ℝ) : g.map ofReal * D.pm y = D.pm (g *ᵥ y) * g.map ofReal := by
  simp only [Datum2.pm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, automorphism_comm_adjoint a, (SemiconjBy.pow_right (automorphism_comm_adjoint a y) 2).eq]
theorem cast_integral_matrix_intertwine (R : Type) [Field R] [CharZero R] {α : SquareMatrix D.n ℚ} {γ δ : IntGL D.n} (e : castMap2 δ * α = α * castMap2 γ) :
    hgZero2 R δ * α.map (Rat.cast : ℚ → R) = α.map (Rat.cast : ℚ → R) * hgZero2 R γ := by
  have k : ∀ γ : IntGL D.n, (Rat.castHom R).mapMatrix (castMap2 γ) = hgZero2 R γ := fun γ => Matrix.ext fun i j => Rat.cast_intCast _
  have := congrArg (Rat.castHom R).mapMatrix e
  rw [map_mul, map_mul, k, k] at this
  exact this

include hc ce
theorem survives (h : y ∈ D.X) : ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * (D.pm y * c.B) = 1 ∧ D.pm y * c.B * G = D.pm y := by
  obtain ⟨F, hF⟩ := (D.pm y * c.B).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e =>
    c.op.2.2.2.1 ((FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.trans hc ce base_point_mem_domain h (FunctionalTranscendence.WronskianJacobian.adjoint_mulVec_basis_eq_neg_I c w) ((mulVec_mulVec _ _ _).trans e)).trans (mulVec_zero _).symm))
  have e : ∀ w, F (D.pm y *ᵥ c.B *ᵥ w) = w := fun w => by rw [mulVec_mulVec]; exact LinearMap.congr_fun hF w
  refine ⟨LinearMap.toMatrix' F * D.pm y, ext_iff_mulVec.2 fun w => ?_, ext_iff_mulVec.2 fun x => ?_⟩
  · simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, projection_idempotent2 h, e, one_mulVec]
  · obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.det_ne_zero5 hc ce base_point_mem_domain h).isUnit) x
    obtain ⟨w, a⟩ := FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c hc ce z
    have : D.pm y *ᵥ x = D.pm y *ᵥ c.B *ᵥ w := by
      rw [← hz]
      simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub, projection_idempotent2 h, a, sub_self, add_zero]
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, this, e]

theorem lam (h : v ∈ c.Ω) (w : Fin c.N → ℂ) :
    D.pm (c.pt v) *ᵥ permutationTags (fderiv ℝ c.pt v w) = I • D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_killingMatrix_det (D := D))) (dotProduct_eq _ _ fun u => ?_)
  rw [dotProduct_comm, dotProduct_comm _ u, ← toBilin'_apply', ← toBilin'_apply']
  change FunctionalTranscendence.WronskianJacobian.bounded_generated_field_properties D _ _ = FunctionalTranscendence.WronskianJacobian.bounded_generated_field_properties D _ _
  rw [map_smul, FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, FunctionalTranscendence.WronskianJacobian.pair2 c hc ce h (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_antiholoProj_eigen (point2 (c.bij.1 v h).1) u), smul_eq_mul]

theorem shiftDerivation (a : hasFamilySizeWithAdvice D g) (h : v ∈ c.Ω) {G : Matrix (Fin c.N) (Fin D.n) ℂ} (e : G * (D.pm (g *ᵥ c.pt v) * c.B) = 1) :
    HasFDerivAt (fun v => c.cd (g *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  have m := fun x (hx : x ∈ c.Ω) => a.2 _ (c.bij.1 x hx).1
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.hAnalytic2.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (F.restrictScalars ℝ) _).comp
      (FunctionalTranscendence.MatrixAnalyticity.analyticAt_coord hc ce base_point_mem_domain (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, rho_inv_mul_rho, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v
    (c.hAnalytic2.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w)
  rw [e2, rho_inv_mul_rho, L.complexify_mulVec2, mulVec_mulVec, ← automorphism_comm_projection a.1, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]

theorem biquadratic_eval_difference_bounds (a : hasFamilySizeWithAdvice D g) : DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v h =>
  let ⟨_, e, _⟩ := survives c hc ce (a.2 _ (c.bij.1 v h).1)
  (shiftDerivation c hc ce a h e).differentiableAt.differentiableWithinAt

include c in
theorem growth_function_comp_automorphism (h : hasFamilySizeWithAdvice D g) {f : Vec2 D.n ℝ → ℂ} (m : f ∈ D.polynomialGrowthFunctions) : (fun y => f (g *ᵥ y)) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (hWitness : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v hWitness).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(holomorphic_iff_chart c).2 ((((holomorphic_iff_chart c).1 a).comp (biquadratic_eval_difference_bounds c hc ce h) fun v hWitness => (mm v hWitness).1).congr
    fun v hWitness => congrArg f (mm v hWitness).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem certificateBoxes (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (cm : IsogenyImageLevelCompatibility) : SL := fun D α h => by
  have a : hasFamilySizeWithAdvice D (realMatrix α) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.basis_change_bijective_surjective h).1.1),
    L.realMatrix_mul_ad_eq_ad_mul h.2.2⟩, h.2.2.2⟩
  have q : (realMatrix α).map ofReal = α.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun i j => ofReal_ratCast _
  have u := automorphism_map_of_real a.1
  have z := fun y hy => (cn D).1 _ u y hy _ (((cn D).2.1 _ a).2 y hy)
  rw [q] at u z
  refine ⟨fun M p => ?_, fun c y hy => ⟨(z y hy).1, AnalyticAt.pi fun p => ?_, fun e => ?_⟩⟩
  · obtain ⟨c, -⟩ := height_bound_of_offdiag D
    obtain ⟨M', p', -, b⟩ := (cm D D α h).2 M p
    refine ⟨M', p', fun k f m => ⟨mem_polynomialGrowth_of_eqOn (growth_function_comp_automorphism c hc ce a ((relMatrix D).mul_mem m.1 ((relMatrix D).pow_mem
      (matrixPointMap_mem_polyGrowth cn (α.map (Rat.cast : ℚ → ℂ))⁻¹) k))) fun y hy => ?_, fun γ i y hy => ?_⟩⟩
    · have e := (z y hy).2.1 (α.map (Rat.cast : ℚ → ℂ))⁻¹
      rw [nonsing_inv_mul _ u.1, matrixPointMap_one cn hy] at e
      beta_reduce
      rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
    · obtain ⟨δ, i', e⟩ := b γ i
      have e1 := (z y hy).2.1 (domainActionMatrix D δ)
      have e2 : realMatrix α *ᵥ act2 γ y = act2 δ (realMatrix α *ᵥ y) :=
        (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (cast_integral_matrix_intertwine ℝ e).symm).trans (mulVec_mulVec _ _ _).symm)
      rw [show domainActionMatrix D δ * _ = _ * domainActionMatrix D γ from cast_integral_matrix_intertwine ℂ e, (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) hy).2.1] at e1
      beta_reduce
      rw [e2, m.2 δ i' _ (a.2 y hy), ← domainActionMatrix, ← domainActionMatrix, ← mul_div_assoc, div_eq_div_iff
        (pow_ne_zero _ (z _ (arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) hy)).1) (pow_ne_zero _ (z y hy).1), mul_right_comm, ← mul_pow, ← e1,
        mul_pow]
      ring
  · obtain ⟨-, -, -, -, m⟩ := hFinMod D c
    exact (m fun y => c.cd (realMatrix α *ᵥ y) p).1 ((holomorphic_iff_chart c).2 (differentiableOn_pi.1 (biquadratic_eval_difference_bounds c hc ce a) p)) _ (c.bij.2 y hy).1
  · obtain ⟨m1, rho_inv_mul_rho, -⟩ := c.bij.2 y hy
    obtain ⟨G, g1, g2⟩ := survives c hc ce hy
    rw [(shiftDerivation c hc ce a m1 (G := G) (by rw [rho_inv_mul_rho, e, g1])).fderiv, rho_inv_mul_rho, q]
    exact Eq.trans (b := (G * (α.map (Rat.cast : ℚ → ℂ) * (D.pm y * c.B))).trace)
      (Finset.sum_congr rfl fun p _ => congrFun (mulVec_single_one _ p) p)
      ((trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc, g2]))

end PureShimura2.LinearGroup.Ab
