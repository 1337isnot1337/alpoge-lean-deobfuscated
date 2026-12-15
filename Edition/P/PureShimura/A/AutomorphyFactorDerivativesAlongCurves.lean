/- Reading edition
Computes derivatives of the automorphy factor along matrix curves through the identity,
relates it to its value at the base point, and establishes analytic dependence on the
matrix.
-/

import P.PureShimura.H.HolomorphicJetOperatorsInCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ChartVectorFieldCalculus
open Matrix Complex Filter Topology NormedSpace
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties BoundedFrobeniusPrime)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff mul_mem12 isAutomorphismMatrix_inv)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain chart2 E automorphyFactor_mul2)
open PureShimura2.FunctionalTranscendence.MatrixAnalyticity (AnalyticMatrixAt)
variable {D : Datum2} {x y : Vec2 D.n ℝ} {ξ η Z Z' : Vec2 D.n ℂ} {G : SquareMatrix D.n ℂ}

def hModLoc (A B : SquareMatrix D.n ℂ) : N.hasGraphSizeBound D.n →L[ℂ] N.hasGraphSizeBound D.n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => of.symm (A * of M * B)
      map_add' := fun M N => (congrArg (· * B) (mul_add A (of M) (of N))).trans (add_mul _ _ _)
      map_smul' := fun c M => (congrArg (· * B) (Matrix.mul_smul A c (of M))).trans (Matrix.smul_mul _ _ _) }
theorem sandwich_apply2 (A B M : SquareMatrix D.n ℂ) : hModLoc A B M = (A * M * B : SquareMatrix D.n ℂ) := rfl
section
open scoped Matrix.Norms.Operator
theorem hasDerivAt_exp_smul_zero2 (A : SquareMatrix D.n ℂ) : HasDerivAt (F := N.hasGraphSizeBound D.n) (fun t : ℂ => (exp (t • A) : SquareMatrix D.n ℂ)) A 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have := (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const A (0 : ℂ))
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
end
open scoped Matrix.Norms.Elementwise
theorem exists_tangent_curve (Z : Vec2 D.n ℂ) : ∃ γ : ℂ → SquareMatrix D.n ℂ, γ 0 = 1 ∧ (∀ t, isAutomorphismMatrix D (γ t)) ∧
    HasDerivAt (F := N.hasGraphSizeBound D.n) γ (ad D.L ℂ Z) 0 :=
  ⟨fun t => exp (t • ad D.L ℂ Z), by simp only [zero_smul, NormedSpace.exp_zero], fun t => by
    simp only [← L.ad_smul]
    exact ⟨isUnit_det_of_right_inverse (L.exp_mul_exp_neg _), L.exp_ad_intertwines_ad _⟩, hasDerivAt_exp_smul_zero2 _⟩
theorem coeff_monomial_sum_of_not_mem : D.co x x = 0 := by
  rw [Datum2.co, show D.pm x *ᵥ permutationTags x = 0 from N.ComplexStructureProjections.minusProj_mulVec_of_mulVec_zero (N.ComplexStructureProjections.ad_mulVec_self _), mulVec_zero, smul_zero]
theorem e2_zero_eq_one : D.e2 0 = 1 := by rw [Datum2.e2, L.ad_zero]; simp
theorem automorphyFactor_eq_at_basepoint (G : SquareMatrix D.n ℂ) (x : Vec2 D.n ℝ) : D.idx5 G x = D.idx5 (G * E D x) D.y₀ := by
  rw [Datum2.idx5, Datum2.idx5, coeff_monomial_sum_of_not_mem, e2_zero_eq_one, mul_one, mul_assoc _ G]
theorem analyticAt_automorphyFactor {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {A : F → SquareMatrix D.n ℂ} {p : F} (h : BoundedEntries (analyticAtSubalgebra p) A)
    (x : Vec2 D.n ℝ) : AnalyticAt ℂ (fun q => D.idx5 (A q) x) p :=
  AnalyticMatrixAt.det (𝕜 := ℂ) (((((BoundedEntries.const _).mul h).mul (BoundedEntries.const _)).mul (BoundedEntries.const _)).add (BoundedEntries.const _))

variable (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties)
include ch idealUnit
theorem hasDerivAt_automorphyFactor_curve {γ : ℂ → SquareMatrix D.n ℂ} (h0 : γ 0 = 1) (h : HasDerivAt (F := N.hasGraphSizeBound D.n) γ (ad D.L ℂ Z) 0) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.idx5 (γ t) x) (la D Z (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := hasFDerivAt_det_one_eq_trace (n := D.n)
  have := a.comp_hasDerivAt_of_eq 0 (((hModLoc (D.bracket2 D.y₀) (E D x * D.bracket2 D.y₀)).hasFDerivAt.comp_hasDerivAt 0 h).add_const
    (1 - D.bracket2 D.y₀ : SquareMatrix D.n ℂ)) (Eq.trans (by rw [h0, mul_one, ← mul_assoc, (chart2 ch idealUnit hx).2.2, EntrywiseAnalyticAt.P.digitCombo_idempotent base_point_mem_domain, add_sub_cancel])
      (congrArg (fun M : SquareMatrix D.n ℂ => M + (1 - D.bracket2 D.y₀)) (sandwich_apply2 _ _ (γ 0)).symm))
  exact (this.congr_deriv ((congrArg A (sandwich_apply2 _ _ _)).trans (b _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (fun M : SquareMatrix D.n ℂ => det (M + (1 - D.bracket2 D.y₀)))
      ((mul_assoc _ _ _).trans (sandwich_apply2 _ _ _).symm))
theorem rel_iff_mul_base_point (hx : x ∈ D.X) (a : isAutomorphismMatrix D G) : movesTo D G x y ↔ movesTo D (G * E D x) D.y₀ y :=
  (((idealUnit D).2.2 _ base_point_mem_domain).2.2.2 _ _ (chart2 ch idealUnit hx).1 (chart2 ch idealUnit hx).2.1).2.1 _ _ a

variable (hbMem : N.AdaptedValuationEstimates)
include hbMem
theorem exists_analytic_coordinate_lift (a : isAutomorphismMatrix D G) (t : movesTo D G D.y₀ y) : ∃ Ψ : N.hasGraphSizeBound D.n → Vec2 D.n ℂ, AnalyticAt ℂ Ψ G ∧
    (∀ Z, fderiv ℂ Ψ G (ad D.L ℂ Z * G : SquareMatrix D.n ℂ) = V D Z (D.co D.y₀ y)) ∧
    ∀ O ∈ 𝓝[D.X] y, ∀ᶠ M in 𝓝 G, isAutomorphismMatrix D M → ∃ y' ∈ O, movesTo D M D.y₀ y' ∧ D.co D.y₀ y' = Ψ M := by
  obtain ⟨Φ, hPhiCond, b, h⟩ := hbMem D _ base_point_mem_domain _ base_point_mem_domain
  obtain ⟨_, -, -, h'⟩ := hbMem D _ base_point_mem_domain _ t.1
  have hy := t.1
  have i := e2_neg_coord_mul_E_eq_one ch hy
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := chart2 ch idealUnit hy
  have hInvMem := isAutomorphismMatrix_inv c1 i'
  have u := mul_nonsing_inv _ a.1
  have e : hModLoc (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) G = (1 : SquareMatrix D.n ℂ) := by
    rw [sandwich_apply2, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, i]
  have m := fun x hx G y a t => (((idealUnit D).2.2 x hx).2.2.2 G y a t).2.1
  refine ⟨fun M => D.co D.y₀ y + Φ (hModLoc (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) M),
    analyticAt_const.add (hPhiCond.comp_of_eq (ContinuousLinearMap.analyticAt _ _) e), fun Z => ?_, fun O hO => ?_⟩
  · have hf := (congrArg (HasFDerivAt Φ (fderiv ℂ Φ (1 : SquareMatrix D.n ℂ))) e).mpr hPhiCond.differentiableAt.hasFDerivAt
    refine (DFunLike.congr_fun ((hf.comp _ (hModLoc _ _).hasFDerivAt).const_add _).fderiv _).trans
      ((congrArg (fderiv ℂ Φ (1 : SquareMatrix D.n ℂ)) (?_ : D.e2 _ * (_ * G) * (G⁻¹ * E D y) = ad D.L ℂ _)).trans (b _ rfl))
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, hInvMem.2, mul_assoc, i, mul_one]
  have t1 : Tendsto (fun M : SquareMatrix D.n ℂ => D.e2 (-D.co D.y₀ y) * M * (G⁻¹ * E D y)) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' ((continuous_const.mul continuous_id).mul continuous_const) _ _ ((sandwich_apply2 _ _ _).symm.trans e)
  have t2 : Tendsto (fun M : SquareMatrix D.n ℂ => M * G⁻¹) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' (continuous_id.mul continuous_const) _ _ u
  filter_upwards [t1.eventually (h _ univ_mem), t2.eventually (h' O hO)] with M hNear4 hInvStep hMemM3
  have a1 := mul_mem12 (mul_mem12 hInvMem hMemM3) (mul_mem12 (isAutomorphismMatrix_inv a u) c1)
  have a2 := mul_mem12 hMemM3 (isAutomorphismMatrix_inv a u)
  obtain ⟨z, -, hZCond, y2⟩ := hNear4 a1
  obtain ⟨y', o, t', -⟩ := hInvStep a2
  refine ⟨y', o, nonsing_inv_mul_cancel_right _ M a.1 ▸ (m _ base_point_mem_domain _ _ a t _ _ a2).1 t',
    (coord_eq_of_mulVec_base ch ((rel_iff_mul_base_point ch idealUnit hZCond.1 c1).1 ((m _ base_point_mem_domain _ _ a1 hZCond _ _ c1).2 ?_)) ?_ ?_).trans
      (congrArg (_ + ·) (y2.trans (congrArg Φ (sandwich_apply2 _ _ _).symm)))⟩
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, i', one_mul]
    exact (rel_iff_mul_base_point ch idealUnit hy a2).1 t'
  · rw [← mulVec_mulVec, exp_mulVec_basepoint_vector (pm_mulVec_coord_eq ch hZCond.1), mulVec_add, mulVec_smul, exp_mulVec_basepoint_vector (pm_mulVec_coord_eq ch hy), exp_mulVec_fixed_of_proj (pm_mulVec_coord_eq ch hy) (pm_mulVec_coord_eq ch hZCond.1),
      smul_add, add_assoc]
  · rw [mulVec_add, pm_mulVec_coord_eq ch hy, pm_mulVec_coord_eq ch hZCond.1]
theorem curve_derivative_at_zero {γ : ℂ → SquareMatrix D.n ℂ} (hStepAux5 : γ 0 = 1) (ga : ∀ s, isAutomorphismMatrix D (γ s)) (hRelation3 : HasDerivAt (F := N.hasGraphSizeBound D.n) γ (ad D.L ℂ Z) 0)
    (hx : x ∈ D.X) : ∃ c : ℂ → Vec2 D.n ℂ, D.co D.y₀ x = c 0 ∧ HasDerivAt c (V D Z (D.co D.y₀ x)) 0 ∧
      ∀ O ∈ 𝓝[D.X] x, ∀ᶠ s in 𝓝 0, ∃ x' ∈ O, movesTo D (γ s) x x' ∧ D.co D.y₀ x' = c s := by
  obtain ⟨c1, c2, -⟩ := chart2 ch idealUnit hx
  obtain ⟨Φ, p1, p2, hPhiSpec⟩ := exists_analytic_coordinate_lift ch idealUnit hbMem c1 c2
  have d1 := (hModLoc 1 (E D x)).hasFDerivAt.comp_hasDerivAt 0 hRelation3
  have e1 : E D x = 1 * γ 0 * E D x := by rw [hStepAux5, one_mul, one_mul]
  have t1 : Tendsto (fun s => 1 * γ s * E D x) (𝓝 0) (𝓝 (E D x)) :=
    d1.continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 e1.symm))
  refine ⟨fun s => Φ (1 * γ s * E D x : SquareMatrix D.n ℂ), ?_, (p1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 e1).congr_deriv
    ((congrArg (fderiv ℂ Φ (E D x)) (congrArg (· * E D x) (one_mul (ad D.L ℂ Z)))).trans (p2 Z)),
    fun O hO => (t1.eventually (hPhiSpec O hO)).mono fun s r => ?_⟩
  · obtain ⟨y', -, r1, r2⟩ := (hPhiSpec _ univ_mem).self_of_nhds c1
    exact ((((idealUnit D).2.2 _ base_point_mem_domain).2.2.2 _ _ c1 c2).1 _ r1 ▸ r2).trans (congrArg Φ e1)
  · obtain ⟨x', o, r1, r2⟩ := r (mul_mem12 (mul_mem12 N.ComplexStructureProjections.one_mem8 (ga s)) c1)
    rw [one_mul] at r1
    exact ⟨x', o, (rel_iff_mul_base_point ch idealUnit hx (ga s)).2 r1, r2⟩
theorem act2 (hx : x ∈ D.X) (a : isAutomorphismMatrix D G) (t : movesTo D G x y) : ∃ ψ : Vec2 D.n ℂ → Vec2 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
    (∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, movesTo D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x')) ∧ ∀ Z,
      fderiv ℂ ψ (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) = V D (G *ᵥ Z) (D.co D.y₀ y) ∧
      fderiv ℂ (fun ξ => D.idx5 (G * D.e2 ξ) D.y₀) (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) =
        (la D (G *ᵥ Z) (D.co D.y₀ y) - la D Z (D.co D.y₀ x)) * D.idx5 G x := by
  obtain ⟨Ψ, hNear4, -, hPsiSpec⟩ := exists_analytic_coordinate_lift ch idealUnit hbMem (mul_mem12 a (chart2 ch idealUnit hx).1) ((rel_iff_mul_base_point ch idealUnit hx a).1 t)
  have hAnalyticMulE : BoundedEntries (analyticAtSubalgebra (D.co D.y₀ x)) fun ξ => G * D.e2 ξ := (BoundedEntries.const _).mul (HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 analyticAt_id))
  obtain ⟨ψ, hAnalytic2, mv⟩ : ∃ ψ : Vec2 D.n ℂ → Vec2 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
      ∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, movesTo D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x') := by
    refine ⟨_, hNear4.comp_of_eq hAnalyticMulE.hAnalytic2 rfl, fun O hO => ?_⟩
    filter_upwards [(hAnalyticMulE.hAnalytic2.continuousAt.tendsto.comp (tendsto_coord_nhdsWithin ch hx)).eventually (hPsiSpec O hO), self_mem_nhdsWithin] with x' q h
    exact (q (mul_mem12 a (chart2 ch idealUnit h).1)).imp fun y' r => ⟨r.1, (rel_iff_mul_base_point ch idealUnit h a).2 r.2.1, r.2.2⟩
  refine ⟨ψ, hAnalytic2, mv, fun Z => ?_⟩
  obtain ⟨γ, hStepAux5, ga, hRelation3⟩ := exists_tangent_curve Z
  have u := mul_nonsing_inv _ a.1
  have hConjGammaZero : G * γ 0 * G⁻¹ = 1 := by rw [hStepAux5, mul_one, u]
  have hConjGammaMem := fun s => mul_mem12 (mul_mem12 a (ga s)) (isAutomorphismMatrix_inv a u)
  have hConjGammaDeriv : HasDerivAt (F := N.hasGraphSizeBound D.n) (fun s => (G * γ s * G⁻¹ : SquareMatrix D.n ℂ)) (ad D.L ℂ (G *ᵥ Z)) 0 :=
    ((hModLoc G G⁻¹).hasFDerivAt.comp_hasDerivAt 0 hRelation3).congr_deriv
      (show G * ad D.L ℂ Z * G⁻¹ = _ by rw [a.2, mul_nonsing_inv_cancel_right _ _ a.1])
  obtain ⟨c, c0, cd, ce⟩ := curve_derivative_at_zero ch idealUnit hbMem hStepAux5 ga hRelation3 hx
  obtain ⟨c', -, hCPrimeCond, hCPrimeSpec⟩ := curve_derivative_at_zero ch idealUnit hbMem (γ := fun s => G * γ s * G⁻¹) hConjGammaZero hConjGammaMem hConjGammaDeriv t.1
  have m := ((idealUnit D).2.2 _ hx).2.2.2
  have ev : ∀ᶠ s in 𝓝 0, ψ (c s) = c' s ∧
      D.idx5 (G * D.e2 (c s)) D.y₀ * D.idx5 (γ s) x = D.idx5 (G * γ s * G⁻¹) y * D.idx5 G x := by
    filter_upwards [ce _ (mv _ univ_mem), hCPrimeSpec _ univ_mem] with s ⟨x', ⟨y', _, s1, s2⟩, hMemX4, hEqX2⟩ ⟨y'', _, hMemY3, hEq34⟩
    have hConjAction := ((m _ _ a t).2.1 _ _ (hConjGammaMem s)).1 hMemY3
    rw [nonsing_inv_mul_cancel_right _ _ a.1] at hConjAction
    rw [← hEqX2, ← s2, ← hEq34, ← automorphyFactor_eq_at_basepoint, ← automorphyFactor_mul2 ch idealUnit hx (ga s) hMemX4, ← automorphyFactor_mul2 ch idealUnit hx a t, nonsing_inv_mul_cancel_right _ _ a.1,
      (m _ _ (mul_mem12 a (ga s)) hConjAction).1 y' (((m _ _ (ga s) hMemX4).2.1 _ _ a).1 s1)]
    exact ⟨rfl, rfl⟩
  refine ⟨(hAnalytic2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).unique
    (hCPrimeCond.congr_of_eventuallyEq (ev.mono fun _ h => h.1)), ?_⟩
  have := ((((analyticAt_automorphyFactor hAnalyticMulE D.y₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).fun_mul
    (hasDerivAt_automorphyFactor_curve ch idealUnit hStepAux5 hRelation3 hx)).unique (((hasDerivAt_automorphyFactor_curve ch idealUnit (γ := fun s => G * γ s * G⁻¹) hConjGammaZero hConjGammaDeriv t.1).mul_const
      (D.idx5 G x)).congr_of_eventuallyEq (ev.mono fun _ h => h.2)))
  simp only [Function.comp_apply, ← c0, ← automorphyFactor_eq_at_basepoint] at this
  rw [hStepAux5, matrixPointMap_one ch idealUnit hx] at this
  linear_combination this

end PureShimura2.scaleFactor5.ChartVectorFieldCalculus
