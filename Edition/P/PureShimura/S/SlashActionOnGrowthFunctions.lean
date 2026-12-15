/- Reading edition
Defines how integral and real matrices act by weighted slash operators on functions,
showing the action is compatible with casts, identity and products, and preserves the
polynomial growth function class.
-/

import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.I.IntegralAutomorphismCuspEstimates
import P.PureShimura.E.EntrywiseMatrixAnalyticity
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.K
open Matrix Complex Filter Topology
open PureShimura2.L (hgZero2 cast_integral_matrix_mul cast_integral_matrix_inv_products ratMatrixToReal_mul realMatrix_one realMatrix_mul_ad_eq_ad_mul basis_change_bijective_surjective)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice ProjectiveThetaImageInvariance domainActionMatrix)
open EntrywiseAnalyticAt.P (relMatrix holomorphic_iff_chart mem_polynomialGrowth_of_eqOn matrixPointMap_mem_polyGrowth matrixPointMap_one base_point_mem_domain)
open FunctionalTranscendence (ThetaCoordinateChange)
open FunctionalTranscendence.MatrixAnalyticity (ratio_scalar_descends analyticAt_coord differentiableAt_complex_of_commute_I)
variable {D : Datum2} {g : SquareMatrix D.n ℝ} {f : ComplexFunction2 D} {y : Vec2 D.n ℝ} {k M : ℕ} {γ : IntGL D.n}

theorem differentiableOn_chart_action (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (c : ThetaCoordinateChange D) (h : hasFamilySizeWithAdvice D g) :
    DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v hWitness => by
  obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e' : ∀ y ∈ D.X, c.cd y = l (D.co D.y₀ y) := fun y hy =>
    (LinearMap.congr_fun e _).symm.trans (congrArg l (c.bij.2 y hy).2.2)
  have a2 : ∀ y ∈ D.X, DifferentiableAt ℝ (fun y => l (D.co D.y₀ y)) y := fun y h =>
    ((ratio_scalar_descends (l.restrictScalars ℝ) _).comp (analyticAt_coord hc ce base_point_mem_domain h)).differentiableAt
  have n := c.op.1.mem_nhds hWitness
  have m := fun x (hx : x ∈ c.Ω) => h.2 _ (c.bij.1 x hx).1
  obtain ⟨m1, hm1Spec, -⟩ := c.bij.2 _ (m v hWitness)
  have d1 : HasFDerivAt (fun v => g *ᵥ c.pt v) _ v :=
    g.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp v (c.hAnalytic2.1 v hWitness).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v := (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v
    (a2 _ (m v hWitness)) d1.differentiableAt).congr_of_eventuallyEq (mem_of_superset n fun x hx => e' _ (m x hx))
  have d3 := (c.hAnalytic2.1 _ m1).differentiableAt.hasFDerivAt
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v d3 d2.hasFDerivAt).unique
    (d1.congr_of_eventuallyEq (mem_of_superset n fun x hx => (c.bij.2 _ (m x hx)).2.1))
  have e2 := (HasFDerivAt.comp (f := c.pt) _ (a2 _ (c.bij.1 _ m1).1).hasFDerivAt d3).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (c.op.1.mem_nhds m1) fun x hx =>
      (e' _ (c.bij.1 x hx).1).symm.trans (c.bij.1 x hx).2))
  have hChainRule : ∀ w, fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) =
      g *ᵥ fderiv ℝ c.pt v w := fun w => congrArg (· w) e1
  refine (differentiableAt_complex_of_commute_I d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)))
    (g := fderiv ℝ (fun y => l (D.co D.y₀ y)) (c.pt (c.cd (g *ᵥ c.pt v)))) (fun w => congrArg (· w) e2)
      ?_).differentiableWithinAt
  rw [hChainRule, c.cr v hWitness, c.cr _ m1, hChainRule, hm1Spec, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h.1.2]

theorem growth_function_comp_automorphism (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (c : ThetaCoordinateChange D) (h : hasFamilySizeWithAdvice D g) (m : f ∈ D.polynomialGrowthFunctions) :
    (fun y => f (g *ᵥ y)) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (hWitness : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v hWitness).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(holomorphic_iff_chart c).2 ((((holomorphic_iff_chart c).1 a).comp (differentiableOn_chart_action hc ce c h) fun v hWitness => (mm v hWitness).1).congr
    fun v hWitness => congrArg f (mm v hWitness).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 _ hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem isHolomorphic_of_local (c : ThetaCoordinateChange D) (h : ∀ y ∈ D.X, isChartAnalyticAt D f y) : D.IsHolomorphicAtIdentity f := (holomorphic_iff_chart c).2 fun v hWitness => by
  obtain ⟨φ, a, b⟩ := h _ (c.bij.1 v hWitness).1
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v hWitness => by
    rw [← (c.bij.2 _ (c.bij.1 v hWitness).1).2.2, (c.bij.1 v hWitness).2]
  rw [e v hWitness] at a
  exact (DifferentiableAt.comp (f := c.B.mulVec) v a.differentiableAt
    c.B.mulVecLin.toContinuousLinearMap.differentiableAt).differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (((((c.hAnalytic2.1.continuousOn v hWitness).tendsto_nhdsWithin fun x hx => (c.bij.1 x hx).1).eventually b).and
        self_mem_nhdsWithin).mono fun x h => h.1.trans (congrArg φ (e x h.2))) hWitness

theorem intSlash_eq_realSlash_cast (γ : IntGL D.n) : EntrywiseAnalyticAt.certificateBoxes D γ k f = certificateBoxes D (hgZero2 ℝ γ) k f :=
  funext fun y => congrArg (f (act2 γ y) / D.idx5 · y ^ k) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)

theorem isGood_realMatrix_of_rational {g : SquareMatrix D.n ℚ} (h : D.EquivariantBasisChanges D g) : hasFamilySizeWithAdvice D (realMatrix g) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (basis_change_bijective_surjective h).1.2), realMatrix_mul_ad_eq_ad_mul h.2.2⟩, h.2.2.2⟩

theorem realMatrix_mul_realMatrix_inv {g : SquareMatrix D.n ℚ} (h : D.EquivariantBasisChanges D g) : realMatrix g * realMatrix g⁻¹ = 1 :=
  (ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix (mul_nonsing_inv g (Ne.isUnit fun z => (isGood_realMatrix_of_rational h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det g).symm.trans ((congrArg _ z).trans (map_zero _)))))).trans realMatrix_one)

theorem den {n : ℕ} (A : SquareMatrix n ℚ) : (Int.castRingHom ℝ).mapMatrix A.num = (A.den : ℝ) • realMatrix A := Matrix.ext fun i j => by
  simpa [realMatrix, mul_comm] using
    congrArg (Rat.cast : ℚ → ℝ) ((div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den i j))

theorem exists_finite_coset_reps {G : Type} [Group G] {Γ Λ : Subgroup G} (h : Γ.relIndex Λ ≠ 0) :
    ∃ Δ : Set G, Δ.Finite ∧ Δ ⊆ Λ ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  have := Subgroup.index_ne_zero_iff_finite.1 h
  refine ⟨Set.range fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Set.finite_range _,
    Set.range_subset_iff.2 fun q => (q.out⁻¹).2, fun γ a => ⟨_, ⟨QuotientGroup.mk ⟨γ, a⟩⁻¹, rfl⟩, ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm

variable (cn : ProjectiveThetaImageInvariance)
include cn
theorem spliceComm (h : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) : D.idx5 (g.map ofReal) y ≠ 0 ∧
    ∀ G, D.idx5 (G * g.map ofReal) y = D.idx5 G (g *ᵥ y) * D.idx5 (g.map ofReal) y :=
  ((cn D).1 _ (EntrywiseAnalyticAt.G.hasFamilySizeWithAdvice.c h) y hy _ (((cn D).2.1 g h).2 y hy)).imp_right And.left

theorem slash_slash_eq_slash_mul (g' : SquareMatrix D.n ℝ) (h : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) : certificateBoxes D g k (certificateBoxes D g' k f) y = certificateBoxes D (g' * g) k f y := by
  unfold certificateBoxes
  rw [mulVec_mulVec, div_div, ← mul_pow, ← (spliceComm cn h hy).2]
  exact congrArg (_ / D.idx5 · y ^ k) (Matrix.map_mul (f := ofRealHom)).symm

theorem slash_one_apply (hy : y ∈ D.X) : certificateBoxes D 1 k f y = f y := by
  unfold certificateBoxes
  rw [one_mulVec, Matrix.map_one _ ofReal_zero ofReal_one, matrixPointMap_one cn hy, one_pow, div_one]

theorem slash_mem_growthFunctions (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (c : ThetaCoordinateChange D) (h : hasFamilySizeWithAdvice D g) (m : f ∈ D.polynomialGrowthFunctions) : certificateBoxes D g k f ∈ D.polynomialGrowthFunctions :=
  mem_polynomialGrowth_of_eqOn (growth_function_comp_automorphism hc ce c h ((relMatrix D).mul_mem m ((relMatrix D).pow_mem (matrixPointMap_mem_polyGrowth cn (g⁻¹.map ofReal)) k))) fun y hy => by
    have e := (spliceComm cn h hy).2 (g⁻¹.map ofReal)
    rw [show g⁻¹.map ofReal * g.map ofReal = 1 from EntrywiseAnalyticAt.G.map_ofReal_mul_eq_one (nonsing_inv_mul g h.1.1), matrixPointMap_one cn hy] at e
    unfold certificateBoxes
    rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl

theorem realAut_of_intAut (h : γ ∈ D.level2 M) : hasFamilySizeWithAdvice D (hgZero2 ℝ γ) := (cn D).2.2.1 γ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence h)

theorem intSlash_slash_eq_slash_mul (β : IntGL D.n) (h : γ ∈ D.level2 M) (hy : y ∈ D.X) : EntrywiseAnalyticAt.certificateBoxes D γ k (EntrywiseAnalyticAt.certificateBoxes D β k f) y = EntrywiseAnalyticAt.certificateBoxes D (β * γ) k f y := by
  rw [intSlash_eq_realSlash_cast, intSlash_eq_realSlash_cast, intSlash_eq_realSlash_cast, slash_slash_eq_slash_mul cn _ (realAut_of_intAut cn h) hy, cast_integral_matrix_mul]

theorem isAut_of (h : hasFamilySizeWithAdvice D (hgZero2 ℝ γ)) : IsAut2 D.L D.y₀ γ :=
  have mp : ∀ y : Vec2 D.n ℤ, (ad D.L ℤ y).map (Int.castRingHom ℝ) = ad D.L ℝ fun i => y i := fun y =>
    Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
  ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (Matrix.map_mul.trans ((congrArg _ (mp x)).trans
    ((h.1.2 _).trans ((congrArg (· * _) ((congrArg (ad D.L ℝ) (funext fun i =>
      ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm)).trans (mp _).symm)).trans Matrix.map_mul.symm)))),
    (Set.image_subset_iff.2 h.2).antisymm fun y hy => ⟨_, ((cn D).2.1 _ h).1.2 y hy,
      (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ h.1.1, one_mulVec])⟩⟩

theorem conj (lv : F.CanonicalHeights2) {g : SquareMatrix D.n ℚ} (h : D.EquivariantBasisChanges D g) : ∃ d, 0 < d ∧ ∀ M, ∀ β ∈ D.level2 (M * d), ∃ β' ∈ D.level2 M,
    hgZero2 ℝ β' * realMatrix g = realMatrix g * hgZero2 ℝ β := by
  have u := realMatrix_mul_realMatrix_inv h
  have u' := mul_eq_one_comm.1 u
  refine ⟨g.den * g⁻¹.den, Nat.pos_of_ne_zero (mul_ne_zero g.den_ne_zero g⁻¹.den_ne_zero), fun M β b => ?_⟩
  have key : ∀ β ∈ D.level2 (M * (g.den * g⁻¹.den)), ∃ T : SquareMatrix D.n ℤ, sameValueAt M T 1 ∧
      (Int.castRingHom ℝ).mapMatrix T = realMatrix g * hgZero2 ℝ β * realMatrix g⁻¹ := fun β b => by
    choose S hS using (((lv D _).1 β).1 b).2
    refine ⟨1 + M • (g.num * of S * g⁻¹.num), fun i j => ⟨_, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩, ?_⟩
    rw [show hgZero2 ℝ β = 1 + ((M : ℝ) * (g.den * g⁻¹.den)) • (Int.castRingHom ℝ).mapMatrix (of S) from Matrix.ext fun i j =>
      (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hS i j))).trans (by simp [one_apply]), map_add, map_one, map_nsmul,
      map_mul, map_mul, den, den, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, t1, t2⟩ := key β b
  obtain ⟨T', -, hTInv⟩ := key _ (inv_mem b)
  have e : T * T' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix 1 by
      rw [map_mul, t2, hTInv, map_one]
      simp only [mul_assoc]
      rw [← mul_assoc (realMatrix g⁻¹), u', one_mul, ← mul_assoc (hgZero2 ℝ β), (cast_integral_matrix_inv_products β).1, one_mul, u])
  exact ⟨⟨T, T', e, mul_eq_one_comm.1 e⟩, ((lv D M).1 _).2 ⟨isAut_of cn ((congrArg (hasFamilySizeWithAdvice D) t2).mpr (EntrywiseAnalyticAt.G.hasFamilySizeWithAdvice.mul (EntrywiseAnalyticAt.G.hasFamilySizeWithAdvice.mul
    (isGood_realMatrix_of_rational h) (realAut_of_intAut cn b)) (inv_eq_right_inv u ▸ ((cn D).2.1 _ (isGood_realMatrix_of_rational h)).1))), t1⟩,
    (congrArg (· * realMatrix g) t2).trans (by simp only [mul_assoc, u', mul_one])⟩

end PureShimura2.scaleFactor5.K
