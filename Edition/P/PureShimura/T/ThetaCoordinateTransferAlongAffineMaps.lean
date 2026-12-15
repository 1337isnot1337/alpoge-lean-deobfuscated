/- Reading edition
Shows polynomial-growth functions pull back along rational affine maps, proves
countability of fiber points satisfying homogeneous theta relations, and expresses theta
coordinates as polynomials in generators times a nonvanishing scalar.
-/

import P.PureShimura.C.CountableFiberIntegralityCriteria
import P.PureShimura.T.ThetaChartContextAndLevelRelations
import P.PureShimura.D.DomainFunctionRingAutomorphicData
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.F.FieldGrowthTransferForProductTheta
import P.PureShimura.L.LieHomomorphismTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.ProductCountability
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.FrobeniusNorm.B Filter
open PureShimura2.FrobeniusNorm.G (PointCountHypotheses restrictedFunctionAlgebra mk guardedPhi extend_apply_of_mem mem_span_image2)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix holomorphic_iff_chart base_point_mem_domain)
open PureShimura2.LinearGroup.Ab (survives lam)
open PureShimura2.DerivationTools (aeval_mul_const_of_homogeneous)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {D D₁ : Datum2} {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} {z : Vec2 D.n ℝ} (l : Top.HasCompatibleGaloisLift D₁ D α z)
include l

open Complex in
theorem polyGrowth_comp_affine (Y : PointCountHypotheses) {f : Vec2 D.n ℝ → ℂ} (k : f ∈ D.polynomialGrowthFunctions) : (fun y => f (realMatrix α *ᵥ y + z)) ∈ D₁.polynomialGrowthFunctions := by
  obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.height_bound_of_offdiag D₁) (Y.height_bound_of_offdiag D)
  obtain ⟨o, C, k, b⟩ := k
  have m : ∀ x ∈ c.Ω, realMatrix α *ᵥ c.pt x + z ∈ D.X := fun x hx => l.mem _ (c.bij.1 x hx).1
  obtain ⟨A, p, e⟩ := (realMatrix α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(holomorphic_iff_chart c).2 ((((holomorphic_iff_chart c').1 o).comp (f := fun v => c'.cd (realMatrix α *ᵥ c.pt v + z)) (fun v h => ?_) fun v h =>
    (c'.bij.2 _ (m v h)).1).congr fun v h => congrArg f (c'.bij.2 _ (m v h)).2.1.symm), |C| * (1 + A + ‖z‖) ^ k, k, fun y hy =>
      (b _ (l.mem y hy)).trans ?_⟩
  · obtain ⟨G, e, -⟩ := survives c' Y.hc Y.ce (m v h)
    have a1 : (realMatrix α).map ofReal * D₁.complexAdjoint (c.pt v) = D.complexAdjoint (realMatrix α *ᵥ c.pt v + z) * (realMatrix α).map ofReal := by
      rw [Datum2.complexAdjoint, Datum2.complexAdjoint, L.ad_complexify, L.ad_complexify]
      exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) ((LinearGroup.SubmoduleModel.real_cast_hom_ad l.lie _).trans (by
        rw [L.ad_add, Matrix.add_mul, l.lieCenter.1, add_zero]))).trans (Matrix.map_mul (f := ofRealHom)))
    have a2 : (realMatrix α).map ofReal * D₁.pm (c.pt v) = D.pm (realMatrix α *ᵥ c.pt v + z) * (realMatrix α).map ofReal := by
      simp only [Datum2.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
    generalize realMatrix α = g at m e a2 ⊢
    obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c'
    have o := c.op.1.eventually_mem h
    have d1 := ((LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.hAnalytic2.1 v h).differentiableAt.hasFDerivAt).add_const z
    have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v :=
      (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v + z) v ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (F.restrictScalars ℝ) _).comp
        (FunctionalTranscendence.MatrixAnalyticity.analyticAt_coord Y.hc Y.ce base_point_mem_domain (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
          (o.mono fun x hx => (hF _ (m x hx)).symm)
    obtain ⟨m1, hmEq, -⟩ := c'.bij.2 _ (m v h)
    have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v + z)) v
      (c'.hAnalytic2.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
        (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D₁.pm (c.pt v) * c.B))).mulVecLin)
      d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
    have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v + z)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
      congrArg (· w) e1
    have q := lam c' Y.hc Y.ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w)
    rw [e2, hmEq, L.complexify_mulVec2, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c Y.hc Y.ce h, mulVec_smul] at q
    change (G * _) *ᵥ w = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero q, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, e, one_mulVec]
  have : ‖realMatrix α *ᵥ y + z‖ ≤ A * ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (add_le_add (e y) le_rfl)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y, norm_nonneg z]) k) (by positivity) (abs_nonneg C)
open MvPolynomial Top.FieldGrowthTransfer LinearGroup in
theorem inducedMap (frameworkInput : F.SpecialPointCountabilityAndDensity) (pd : ProductDatumExists) (lp : productCompat) (productCompatibility_holds : ProductCompatibility3) (sp : LinearGroup.BoundedSymplecticDiagonalization) (ignoreExtra : positiveRepresentationTraceBounds) (C : D.ThetaFamilyData) (C₁ : D₁.ThetaFamilyData) {x} (hx : x ∈ D₁.X) :
    {x' ∈ D.X | ∀ n (Q : MvPolynomial (_ × _) AlgNumbers), Q.IsHomogeneous n → (∀ y ∈ D₁.X, aeval (fun p => C₁.θ 3 y p.1 *
      C.θ 3 (realMatrix α *ᵥ y + z) p.2) Q = 0) → aeval (fun p => C₁.θ 3 x p.1 * C.θ 3 x' p.2) Q = 0}.Countable := by
  obtain ⟨E, e, hPd⟩ := pd D₁ D
  obtain ⟨U, -, -, hU⟩ := (sp D₁).1
  obtain ⟨G, inducedMap⟩ := (productCompatibility_holds D₁ D E e hPd).1 U α
  have hSubgroup := ((productCompatibility_holds D₁ D E e hPd).2.2 U α G inducedMap).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (frameworkInput D₁).2.2 ⊤ D₁.y₀ ⟨base_point_mem_domain, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩⟩
  obtain ⟨hLieMem, hProgression⟩ := special_and_comparison_of_lift l.lie l.lieCenter cm (l.mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, hBranch⟩ := ignoreExtra D₁ D E e hPd C₁ C 3 U α G y₁ _ three_pos dvd_rfl hProgression inducedMap
  have sg : ∀ y y', stateAt e (C₁.θ 3) (C.θ 3) (prob e y y') = fun p => C₁.θ 3 y p.1 * C.θ 3 y' p.2 := fun y y' =>
    _root_.funext fun p => by rw [stateAt, baseChangePointMap_inl, baseChangePointMap_inr]
  refine (countable_fiber (z := z) e lp hPd hSubgroup y₁ x).mono fun x' ⟨h1, h2⟩ => t2.ge ⟨(hPd.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩
  obtain ⟨n, P, a, -, rfl⟩ := t1 hf
  refine (Submodule.span_le (p := LinearMap.ker (aeval (stateAt e (C₁.θ 3) (C.θ 3) (prob e x x'))).toLinearMap)).2 ?_ (hBranch cm hLieMem n P a fun τ b => (t2.le b).2 _ hf)
  rintro Q ⟨hQDeg, hQCoeff, hQEval⟩
  obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgNumbers ℂ) (x := Q)).2 fun c k => by
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 k; exact ⟨⟨_, hQCoeff d⟩, rfl⟩
  refine (aeval_map_algebraMap ℂ _ Q).trans (sg x x' ▸ h2 n Q (.of_map Subtype.val_injective hQDeg) fun y hy => sg y _ ▸
    (aeval_map_algebraMap ℂ _ Q).symm.trans (hQEval _ (PrimeFiltrationFamily.subset_arithmetic_saturation _ _ ⟨(hPd.2.1 _ _).2 ⟨hy, l.mem y hy⟩, ?_⟩)))
  rw [baseChangePointMap_sub, hSubgroup, add_sub_add_right_eq_sub, mulVec_sub]
  exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
omit l
variable {T : AuxiliaryBounds} (o : TorsionExponents T D) {C : D.ThetaFamilyData} {M : ℕ} {m : T.termModel}
theorem ev_smul_section_mem (t : ℂˣ) (f : T.R) : (fun y => T.ev (t • o.sec y) f) ∈ relMatrix D := by
  obtain ⟨N, g, d, rfl⟩ := T.inducedMap f
  refine Set.mem_of_eq_of_mem (by ext; simp [fun j => ev_smul_of_homogeneous (d j)]) (sum_mem fun j (_ : j ∈ Finset.range N) =>
    (relMatrix D).smul_mem (x := fun y => T.ev (o.sec y) (g j)) ?_ (t.1 ^ j))
  obtain ⟨A, a, b⟩ := T.exists_finite_valuation_conditions (g j)
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact ((o.coordForm M j _ p).2 ⟨1, fun _ => 1, fun _ => g j, fun _ => ⟨d j, fun a γ s t => b a (q a γ s t)⟩, by simp⟩).1
variable {o}
open MvPolynomial in
theorem exists_polynomial_theta_representation (exceptionRateNNReal : FrobeniusNorm.ModularFormStatement) (p : 0 < M) (t : 3 ∣ M) (is : Is o 1 C M m) (x : T.X) : ∃ (B : _ → MvPolynomial m.κ AlgNumbers) (s : T.X → ℂ), s x ≠ 0 ∧
    ∀ x i, aeval (fun k => T.ev x (m.z k)) (B i) = C.θ 3 (o.pr x) i * s x := by
  obtain ⟨A, l⟩ := exists_level_subgroup (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := thetaChar_of_generated_invariants (isBoundedMeasurable2.hkBound5 D).choose_spec p t is exceptionRateNNReal 3 A three_pos dvd_rfl l
  simp only [isBoundedMeasurable2.point2, isBoundedMeasurable2.rational_action_one] at vr
  choose s s0 e using vr
  obtain ⟨k, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (proj_mem2 (o := o) x))
  choose B q using fun I => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full (b I)).1 fun g k =>
    (dg I).2 g ((l g).2 (((is.level2 g).1 k).imp fun _ => And.imp_left fun s => LinearGroup.roundedWeight_le_scaled t s)))
  exact ⟨fun i => B (Fin.cons i fun _ => k), fun x => s x * C.θ 3 (o.pr x) k ^ a, mul_ne_zero (s0 x) (pow_ne_zero _ n), fun x i =>
    (comp_aeval_apply _ _ _).symm.trans ((congrArg _ (q _)).trans ((e x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm])))⟩
theorem period_map_of_bounded_extension (Y : PointCountHypotheses) (integralInput2 : FrobeniusNorm.analyticDivisionProperty) (exceptionRateNNReal : FrobeniusNorm.ModularFormStatement) (pd : LinearGroup.ProductDatumExists) (lp : LinearGroup.productCompat) (productCompatibility_holds : LinearGroup.ProductCompatibility3) (sp : LinearGroup.BoundedSymplecticDiagonalization) (ignoreExtra : LinearGroup.positiveRepresentationTraceBounds) (auxGenerator2 : ExistsExtensionHolomorphicIntegral) :
    AffineSubdomainModelPullback := by
  intro D C M T o m p t is D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ hOrbit α z l
  obtain ⟨T', m', e, can, auxGenerator2⟩ := auxGenerator2 D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ hOrbit
  obtain ⟨c, -⟩ := Y.height_bound_of_offdiag D₁
  haveI := FrobeniusNorm.G.hermitianDomain2 Y (D := D₁)
  haveI := FrobeniusNorm.G.norm2 c Y integralInput2
  choose τ hSecEq using fun x => (o₁.im.2 _ x).1 (o₁.sc _ (proj_mem2 x)).1
  have hPrSec : ∀ {T D} (o : TorsionExponents T D) (t : ℂˣ), ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun o t y k => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y k).1
  have hEvMem : ∀ f, (fun y => T.ev (o.sec (realMatrix α *ᵥ y + z)) f) ∈ D₁.polynomialGrowthFunctions := fun f => by simpa only [one_smul] using polyGrowth_comp_affine l Y (ev_smul_section_mem o 1 f)
  obtain ⟨S, s1, s2, hSl⟩ : ∃ S : HasLocalProductExpansion m m₁ (restrictedFunctionAlgebra D₁), (∀ y, S.σ y = o₁.sec y) ∧ (∀ x, S.π x = o₁.pr x) ∧ ∀ y, S.l y = o.sec (realMatrix α *ᵥ y + z) :=
    ⟨⟨_, fun x => ⟨_, proj_mem2 x⟩, τ, _, fun x => (hSecEq x).symm, fun t y => ⟨Subtype.ext (hPrSec o₁ t y y.2), (inv_mul_eq_one.1 (isBoundedMeasurable2.unit_eq_one_of_coords_fixed (m := m₁)
      (x := o₁.sec y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 ((hSecEq _).trans (by rw [hPrSec o₁ t y y.2]))]))⟩, fun t f => (mk (ev_smul_section_mem o₁ t f)).2,
      fun f => (mk (hEvMem f)).2, fun x₁ => ⟨_, (inducedMap l Y.frameworkInput pd lp productCompatibility_holds sp ignoreExtra C C₁ (proj_mem2 (o := o₁) x₁)).image o.sec, fun x h => by
        refine ((o.im.2 _ x).1 (o.sc _ (proj_mem2 x)).1).imp fun s q => ⟨_, ⟨_, ⟨proj_mem2 x, fun n Q a b => ?_⟩, rfl⟩, q⟩
        obtain ⟨⟨B, u, u0, i⟩, B₁, v, v0, j⟩ := And.intro (exists_polynomial_theta_representation exceptionRateNNReal p t is x) (exists_polynomial_theta_representation exceptionRateNNReal p₁ t₁ hOrbit x₁)
        have k : ∀ x₁ x, MvPolynomial.aeval (traceOrthogonalCenter m m₁ x₁ x) (MvPolynomial.aeval (fun p => (B₁ p.1).rename .inl * (B p.2).rename .inr) Q) =
            MvPolynomial.aeval (fun p => C₁.θ 3 (o₁.pr x₁) p.1 * C.θ 3 (o.pr x) p.2) Q * (v x₁ * u x) ^ n := fun x₁ x => by
          rw [MvPolynomial.comp_aeval_apply, ← aeval_mul_const_of_homogeneous a]
          simp only [map_mul, MvPolynomial.aeval_rename, traceOrthogonalCenter, Sum.elim_comp_inl, Sum.elim_comp_inr, i, j, mul_mul_mul_comm]
        exact (mul_eq_zero.1 ((k _ _).symm.trans (h _ fun y t s => by
          rw [k, hPrSec o₁ t y y.2, hPrSec o s _ (l.mem y y.2), b y y.2, zero_mul]))).resolve_right (pow_ne_zero _ (mul_ne_zero v0 u0))⟩⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨b, prodB, N, W, ok, hCastVal⟩ := S.embedInterval
  choose ι n0 using fun y => m.exists_ev_ne_zero (S.l y)
  obtain ⟨s, ws⟩ : ∃ s : Fin N → D₁.X → ℂ, ∀ a i y, W a i y = s a y * S.η i y :=
    ⟨fun a y => W a (ι y) y / S.η (ι y) y, fun a i y => (eq_div_of_mul_eq (n0 y) ((ok a).2 i _ y)).trans (mul_div_right_comm _ _ _)⟩
  have hs : ∀ a, DifferentiableOn ℂ (fun v => guardedPhi (s a) (c.pt v)) c.Ω := fun a v h => by
    have d := (holomorphic_iff_chart c).1 (hEvMem (m.z (ι ⟨_, (c.bij.1 v h).1⟩))).1 v h
    have n := hSl _ ▸ n0 ⟨_, (c.bij.1 v h).1⟩
    refine (((holomorphic_iff_chart c).1 (mem_span_image2 ⟨_, ((ok a).1 (ι ⟨_, (c.bij.1 v h).1⟩)).1⟩).1 v h).mul (d.inv n)).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [Tendsto.eventually_ne d.continuousWithinAt n, self_mem_nhdsWithin] with u q r
    refine (eq_mul_inv_iff_mul_eq₀ q).2 ?_
    simp only [extend_apply_of_mem _ (c.bij.1 u r).1, ws, HasLocalProductExpansion.η, hSl]
  have sc : ∀ (t : ℂˣ) y, S.π (e.x (t • y)) = S.π (e.x y) ∧ S.τ (e.x (t • y)) = t * S.τ (e.x y) := fun t y => by
    have := S.e' (t * S.τ (e.x y)) (S.π (e.x y)); rwa [mul_smul, S.e, ← (e.act y).1] at this
  let σ (a y) := (S.τ (e.x y)).1 ^ b * s a (S.π (e.x y))
  let Λ (a) : T.R →ₐ[AlgNumbers] (T'.X → ℂ) := Pi.algHom _ _ fun y =>
    (Polynomial.eval₂AlgHom (T.ev (S.l (S.π (e.x y)))) (σ a y) fun _ => .all _ _).comp T.indicatorWeight
  have ev : ∀ a j f, T.extendedDegree j f → ∀ y, Λ a f y = σ a y ^ j * T.ev (S.l (S.π (e.x y))) f := fun a j f d y =>
    (congrArg (Polynomial.eval₂ _ _) (torusCoaction_homogeneous d)).trans ((Polynomial.eval₂_monomial _ _).trans (mul_comm _ _))
  have hm : ∀ a j f, T.extendedDegree j f → harm (b * j) (Λ a f) := fun a j f d t y => by
    simp only [ev a j f d, σ, sc, Units.val_mul, mul_pow, pow_mul, mul_assoc]
  have k : ∀ a j f, T.extendedDegree j f → (E T').toRingHom.IsIntegralElem (Λ a f) → Λ a f ∈ (E T').range := fun a j f d ⟨P, q, r⟩ =>
    ((auxGenerator2 _ _ (hm a j f d)).2 ⟨(holomorphic_iff_chart c).2 ((((hs a).pow j).mul ((holomorphic_iff_chart c).1 (hEvMem f).1)).congr fun v h => by
      have := S.e' 1 ⟨_, (c.bij.1 v h).1⟩
      rw [one_smul, s1] at this
      simp [ev a j f d, σ, this, extend_apply_of_mem _ (c.bij.1 v h).1, hSl]), P, q, fun y =>
      (Polynomial.hom_eval₂ P _ (Pi.evalRingHom (fun _ => ℂ) y) _).symm.trans (congrFun r y)⟩).imp fun _ => funext
  let ψ := (AlgEquiv.ofInjective (E T') fun _ _ q => eq_of_agree_on_eigenvectors (congrFun q)).symm
  have hEPsi : ∀ u, E T' (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (E T').range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (E T').range := m.aLeM (S := ((E T').range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => let ⟨P, q, r⟩ := ((ok a).1 i).2
        k a 1 _ (m.hOneLeZ2 i) ⟨_, q.map (e.r : T₁.R →+* T'.R), (Polynomial.eval₂_map _ _ _).trans ((Polynomial.eval₂_congr
          (RingHom.ext fun f => funext fun y => by exact (e.act y).2.2 f) (funext fun y => by simp [ev a 1 _ (m.hOneLeZ2 i), σ, ws, HasLocalProductExpansion.η, mul_assoc]; rfl) rfl).trans
          ((Polynomial.hom_eval₂ P _ (Pi.ringHom fun y => Pi.evalRingHom (fun _ => ℂ) (e.x y)) _).symm.trans ((congrArg _ r).trans (map_zero _))))⟩
    obtain ⟨n, g, d, rfl⟩ := T.inducedMap f
    letI := (E T').toRingHom.toAlgebra
    exact map_sum (Λ a) _ _ ▸ sum_mem fun j _ => k a j _ (d j) ((m.isIntegral_over_A_top (g j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (E T').range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => hEPsi ⟨_, u f f.2⟩) :)
  refine ⟨T', m', e, ⟨_, N, fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), σ, b, ⟨prodB, fun a j f d =>
    ⟨(hEPsi ⟨_, r a f⟩).symm.subst (motive := harm _) (hm a j f d), fun y => (congrFun (hEPsi _) y).trans (ev a j f d y)⟩⟩, fun y =>
      (hCastVal (S.π (e.x y))).imp fun a ⟨i, n⟩ => mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (left_ne_zero_of_mul (ws a i _ ▸ n))⟩,
    can, fun y => ?_, fun j f d => ((auxGenerator2 j _ d).1 ⟨f, fun _ => rfl⟩).1⟩
  rw [← s2]
  exact (congrArg o.pr (hSl _)).trans (o.sc _ (l.mem _ (S.π _).2)).1

end PureShimura2.Lattice3.ProductCountability
