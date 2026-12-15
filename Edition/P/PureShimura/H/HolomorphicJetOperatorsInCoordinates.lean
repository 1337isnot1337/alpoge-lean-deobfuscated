/- Reading edition
Defines first-order differential operators on functions over the domain and shows that, in
holomorphic coordinates, real exponential-flow derivatives match an explicit analytic
operator preserving local analyticity.
-/

import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.P.ProjectorLiftDeterminantCocycle
import P.PureShimura.E.EntrywiseMatrixAnalyticity
import P.PureShimura.A.AnalyticMatricesAndEigenprojections
import P.PureShimura.E.ExponentialAdjointAutomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ChartVectorFieldCalculus
open Matrix Complex Filter Topology NormedSpace
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties BoundedFrobeniusPrime)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff mul_mem12 isAutomorphismMatrix_inv)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain chart2 E automorphyFactor_mul2)
open PureShimura2.FunctionalTranscendence.MatrixAnalyticity (AnalyticMatrixAt)
variable {D : Datum2} {x y : Vec2 D.n ℝ} {ξ η Z Z' : Vec2 D.n ℂ} {f f' g : ComplexFunction2 D} {φ ψ : Vec2 D.n ℂ → ℂ} {k l : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S)
theorem right_independent_of_basis_change (v : Vec2 D.n R) : v = ∑ i, v i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
theorem ad_map_ringHom (v : Vec2 D.n R) : ad D.L S (τ ∘ v) = (ad D.L R v).map τ := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem map_mulVec_comp (G : SquareMatrix D.n R) (v : Vec2 D.n R) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem map_mem7 {G : SquareMatrix D.n R} (h : isAutomorphismMatrix D G) : isAutomorphismMatrix D (G.map τ) := ⟨by
    have := h.1.map τ
    rwa [RingHom.map_det] at this, fun v => by
  have k : ∀ i, G.map τ * ad D.L S (Pi.single i 1) = ad D.L S (G.map τ *ᵥ Pi.single i 1) * G.map τ := fun i => by
    rw [show (Pi.single i 1 : Vec2 D.n S) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      map_mulVec_comp, ad_map_ringHom, ad_map_ringHom, ← Matrix.map_mul, ← Matrix.map_mul, h.2]
  rw [right_independent_of_basis_change v]
  simp only [mulVec_sum, mulVec_smul, L.ad_sum, L.ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, k]⟩
end
theorem isAutomorphism_map_ofReal {G : SquareMatrix D.n ℝ} (h : isAutomorphismMatrix D G) : isAutomorphismMatrix D (G.map ofReal) := map_mem7 ofRealHom h
theorem movesTo_map_ofReal2 {G : SquareMatrix D.n ℝ} (h : G *ᵥ x ∈ D.X) : movesTo D (G.map ofReal) x (G *ᵥ x) :=
  ⟨h, by rw [← L.complexify_mulVec2, sub_self, mulVec_zero]⟩

theorem exp_mulVec_fixed_of_proj (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : D.e2 ξ *ᵥ η = η := by
  have : ad D.L ℂ ξ *ᵥ η = 0 := by
    rw [← k, mulVec_mulVec]
    exact (congrArg (· *ᵥ η) (N.ComplexStructureProjections.ad_mul_minusProj_eq_zero (N.ComplexStructureProjections.ResidueVector base_point_mem_domain) h)).trans (zero_mulVec _)
  simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]
theorem exp_mulVec_basepoint_vector (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.e2 ξ *ᵥ permutationTags D.y₀ = permutationTags D.y₀ + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ permutationTags D.y₀ = I • ξ := by rw [L.ad_mul_vec_antisymm, N.ComplexStructureProjections.mulVec_eq_neg_I_of_minusProj_fixed (N.ComplexStructureProjections.ResidueVector base_point_mem_domain) h, neg_smul, neg_neg]
  simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_smul, N.ComplexStructureProjections.ad_mulVec_self,
    smul_zero, add_zero]
theorem proj_mul_ad_eq_zero (k : D.pm D.y₀ *ᵥ η = η) : D.bracket2 D.y₀ * ad D.L ℂ η = 0 := by
  have a := EntrywiseAnalyticAt.P.hDistLe6 base_point_mem_domain k
  have b := EntrywiseAnalyticAt.P.hDistLe6 base_point_mem_domain (w := -η) (by rw [mulVec_neg, k])
  rw [Datum2.e2, L.ad_neg, neg_sq, mul_add, mul_add, mul_neg] at b
  rw [Datum2.e2, mul_add, mul_add] at a
  linear_combination (norm := module) (2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • b
theorem hasDerivAt_mul_curve (A B : SquareMatrix D.n ℂ) {G : ℝ → SquareMatrix D.n ℂ} {G' : SquareMatrix D.n ℂ} (h : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0)
    (C : SquareMatrix D.n ℂ) : HasDerivAt (F := N.hasGraphSizeBound D.n) (fun t => (A * G t * B + C : SquareMatrix D.n ℂ)) (A * G' * B : SquareMatrix D.n ℂ) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun p _ => (HasDerivAt.fun_sum fun q _ => (h q p).const_mul _).mul_const _).add_const _
section
open scoped Matrix.Norms.Operator
theorem hasDerivAt_exp_smul_entry2 {n : ℕ} (A : SquareMatrix n ℝ) (i j : Fin n) : HasDerivAt (fun t : ℝ => exp (t • A) i j) (A i j) 0 := by
  have := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const A (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this
end
variable (D) in
abbrev expAdFlow (v : Vec2 D.n ℝ) (t : ℝ) : SquareMatrix D.n ℝ := exp (ad D.L ℝ (t • v))
theorem expPath_zero (v : Vec2 D.n ℝ) : expAdFlow D v 0 = 1 := by rw [expAdFlow, zero_smul, L.ad_zero, NormedSpace.exp_zero]
theorem hasDerivAt_expPath_entry (v : Vec2 D.n ℝ) (i j) : HasDerivAt (fun t => (expAdFlow D v t).map ofReal i j) (ad D.L ℂ (permutationTags v) i j) 0 := by
  simp only [expAdFlow, L.ad_smul, L.ad_complexify]
  exact (hasDerivAt_exp_smul_entry2 _ i j).ofReal_comp
theorem expPath_isGood (v : Vec2 D.n ℝ) (t : ℝ) : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (expAdFlow D v t) := L.exp_ad_preserves_domain D _
theorem tendsto_expPath_mulVec (v : Vec2 D.n ℝ) (hx : x ∈ D.X) : Tendsto (fun t => expAdFlow D v t *ᵥ x) (𝓝 0) (𝓝[D.X] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (expPath_isGood v t).2 x hx⟩
  refine Continuous.tendsto' ?_ _ _ (by rw [expPath_zero, one_mulVec])
  simp only [expAdFlow, L.ad_smul]
  exact (L.continuous_exp_smul_const _).matrix_mulVec continuous_const
theorem hasFDerivAt_det_one_eq_trace {n : ℕ} : ∃ T : (Fin n → Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun M : Fin n → Fin n → ℂ => det M) T (1 : SquareMatrix n ℂ) ∧
    ∀ V : SquareMatrix n ℂ, T V = V.trace := by
  have a : DifferentiableAt ℂ (fun M : Fin n → Fin n → ℂ => det M) (1 : SquareMatrix n ℂ) :=
    (AnalyticMatrixAt.det (𝕜 := ℂ) (F := fun M : Fin n → Fin n → ℂ => M) fun i j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt _).differentiableAt
  refine ⟨_, a.hasFDerivAt, fun V => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ t : ℂ, det (1 + t • V) = 1 + trace V * t + p.eval t * t ^ 2 :=
    ⟨_, fun t => det_one_add_smul t V⟩
  refine (N.ComplexStructureProjections.coordinateTransformDerivatives (ψ := fun t => trace V + p.eval t * t) (c := 1) a
    ((p.differentiableAt.mul differentiableAt_id).const_add _) fun t => (hp t).trans ?_).trans (by simp)
  rw [smul_eq_mul]
  ring

variable (D) in
def V (Z ξ : Vec2 D.n ℂ) : Vec2 D.n ℂ := D.pm D.y₀ *ᵥ D.e2 (-ξ) *ᵥ Z
variable (D) in
def la (Z ξ : Vec2 D.n ℂ) : ℂ := (D.bracket2 D.y₀ * ad D.L ℂ Z * (D.e2 ξ * D.bracket2 D.y₀)).trace
variable (D) in
def T (k : ℕ) (Z : Vec2 D.n ℂ) (φ : Vec2 D.n ℂ → ℂ) (ξ : Vec2 D.n ℂ) : ℂ := fderiv ℂ φ ξ (V D Z ξ) - k * la D Z ξ * φ ξ
variable (D) in
def complexDirectionalOp (k : ℕ) (Z : Vec2 D.n ℂ) (f : ComplexFunction2 D) : ComplexFunction2 D := fun y => directionalDerivative13 D k (re ∘ Z) f y + I * directionalDerivative13 D k (im ∘ Z) f y
def DegreeCompatible (φ : Vec2 D.n ℂ → ℂ) (f : ComplexFunction2 D) (y : Vec2 D.n ℝ) : Prop :=
  AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
theorem jets_cons (w : List (Vec2 D.n ℂ)) : jets D k (Z :: w) f = complexDirectionalOp D k Z (jets D k w f) := rfl
theorem jets_append_singleton (w : List (Vec2 D.n ℂ)) : jets D k (w ++ [Z]) f = jets D k w (complexDirectionalOp D k Z f) := List.foldr_append
theorem T_add_smul (a : ℂ) : T D k (a • Z + Z') φ ξ = a * T D k Z φ ξ + T D k Z' φ ξ := by
  simp only [T, V, la, mulVec_add, mulVec_smul, L.ad_add, L.ad_smul, mul_add, add_mul, map_add, map_smul, trace_add,
    mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring
theorem diffOp_eq_fderiv_of_fixed (h : D.pm D.y₀ *ᵥ ξ = ξ) (e : D.pm D.y₀ *ᵥ η = η) : T D k η φ ξ = fderiv ℂ φ ξ η := by
  rw [T, V, la, proj_mul_ad_eq_zero e, exp_mulVec_fixed_of_proj (by rw [mulVec_neg, h]) e, e, zero_mul, trace_zero, mul_zero, zero_mul, sub_zero]
theorem analyticAt_fderiv_apply4 {v : Vec2 D.n ℂ → Vec2 D.n ℂ} (h : AnalyticAt ℂ φ ξ) (a : AnalyticAt ℂ v ξ) :
    AnalyticAt ℂ (fun ξ => fderiv ℂ φ ξ (v ξ)) ξ :=
  ((ContinuousLinearMap.id ℂ (Vec2 D.n ℂ →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv a
theorem analyticAt_diffOp (h : AnalyticAt ℂ φ ξ) : AnalyticAt ℂ (T D k Z φ) ξ :=
  have i : HasPolynomialCoordinates (analyticAtSubalgebra ξ) fun v : Vec2 D.n ℂ => v := vector_mem_analyticAt_iff.2 analyticAt_id
  (analyticAt_fderiv_apply4 h (vector_mem_analyticAt_iff.1 ((BoundedEntries.const _).modularAction ((HasPolynomialCoordinates.e2 i.neg2).modularAction (HasPolynomialCoordinates.const Z))))).sub ((analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ => ((BoundedEntries.const _).mul ((HasPolynomialCoordinates.e2 i).mul (BoundedEntries.const _))) j j)).mul h)
theorem DegreeCompatible.self (h : DegreeCompatible φ f y) (hy : y ∈ D.X) : f y = φ (D.co D.y₀ y) := h.2.self_of_nhdsWithin hy
theorem DegreeCompatible.congr (h : DegreeCompatible φ f y) (e : f =ᶠ[𝓝[D.X] y] g) : DegreeCompatible φ g y :=
  ⟨h.1, (h.2.and e).mono fun _ a => a.2.symm.trans a.1⟩

variable (ch : BoundedFrobeniusPrime)
include ch
theorem pm_mulVec_coord_eq (hx : x ∈ D.X) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := (((ch D).1 _ base_point_mem_domain).2 x hx).1
theorem coord_eq_of_mulVec_base {G : SquareMatrix D.n ℂ} (t : movesTo D G D.y₀ y) (e : G *ᵥ permutationTags D.y₀ = permutationTags D.y₀ + I • η) (k : D.pm D.y₀ *ᵥ η = η) :
    D.co D.y₀ y = η := by
  have d := (((ch D).1 _ base_point_mem_domain).2 y t.1).2.2.1
  have z : D.pm y * D.bracket2 y = 0 := (N.ComplexStructureProjections.mul_projections_of_mul_eq_neg_I (N.ComplexStructureProjections.ratEmbed_mul (N.ComplexStructureProjections.ResidueVector t.1))).2
  have h : D.pm y *ᵥ D.bracket2 y *ᵥ _ = D.pm y *ᵥ _ := congrArg (D.pm y *ᵥ ·) t.2
  rw [mulVec_mulVec, z, zero_mulVec, e, mulVec_sub, show D.pm y *ᵥ permutationTags y = 0 from N.ComplexStructureProjections.minusProj_mulVec_of_mulVec_zero (N.ComplexStructureProjections.ad_mulVec_self _),
    mulVec_add, mulVec_smul, zero_sub] at h
  have a : (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) *ᵥ η = I • D.pm y *ᵥ permutationTags D.y₀ := by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, k, sub_mulVec 1 (D.pm D.y₀), one_mulVec, k, sub_self, mulVec_zero,
      add_zero, eq_neg_of_add_eq_zero_left (neg_eq_zero.1 h.symm), smul_neg, smul_smul, I_mul_I, neg_smul, neg_neg, one_smul]
  rw [Datum2.co, ← mulVec_smul, ← a, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
theorem tendsto_coord_nhdsWithin (hy : y ∈ D.X) : Tendsto (D.co D.y₀) (𝓝[D.X] y) (𝓝 (D.co D.y₀ y)) := ((ch D).1 _ base_point_mem_domain).1 y hy
theorem DegreeCompatible.controlled_approx_of_same_point (h : DegreeCompatible φ f y) (hy : y ∈ D.X) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ DegreeCompatible φ f x :=
  (eventually_mem_nhdsWithin).and
    (((tendsto_coord_nhdsWithin ch hy).eventually h.1.eventually_analyticAt).and (eventually_eventually_nhdsWithin.2 h.2))
theorem e2_neg_coord_mul_E_eq_one (hx : x ∈ D.X) : D.e2 (-D.co D.y₀ x) * E D x = 1 :=
  FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.e2_neg_mul_self D.mem (N.ComplexStructureProjections.mulVec_eq_neg_I_of_minusProj_fixed (N.ComplexStructureProjections.ResidueVector base_point_mem_domain) (pm_mulVec_coord_eq ch hx))

variable (idealUnit : domainAutomorphismProperties)
include idealUnit
theorem matrixPointMap_one (hx : x ∈ D.X) : D.idx5 1 x = 1 := by
  rw [EntrywiseAnalyticAt.P.matrixPointMap_eq_det_lift, EntrywiseAnalyticAt.P.liftToGenericFiber_eq_one (by rw [one_mul, (chart2 ch idealUnit hx).2.2, EntrywiseAnalyticAt.P.digitCombo_idempotent base_point_mem_domain]), det_one]
theorem automorphyFactor_ne_zero2 {G : SquareMatrix D.n ℂ} (hx : x ∈ D.X) (a : isAutomorphismMatrix D G) (t : movesTo D G x y) : D.idx5 G x ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((automorphyFactor_mul2 ch idealUnit hx a t G⁻¹).symm.trans (by rw [nonsing_inv_mul _ a.1, matrixPointMap_one ch idealUnit hx]))
theorem hasDerivAt_factor_expPath (v : Vec2 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.idx5 ((expAdFlow D v t).map ofReal) x) (la D (permutationTags v) (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := hasFDerivAt_det_one_eq_trace (n := D.n)
  have := (a.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (hasDerivAt_mul_curve (D.bracket2 D.y₀) (E D x * D.bracket2 D.y₀) (hasDerivAt_expPath_entry v) (1 - D.bracket2 D.y₀)) (by
    rw [expPath_zero, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, ← mul_assoc, (chart2 ch idealUnit hx).2.2, EntrywiseAnalyticAt.P.digitCombo_idempotent base_point_mem_domain,
      add_sub_cancel])
  simp only [Datum2.idx5, mul_assoc _ (D.e2 _)]
  exact this.congr_deriv (b _)

variable (hbMem : N.AdaptedValuationEstimates)
include hbMem
theorem hasDerivAt_coord_expPath (v : Vec2 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.co D.y₀ (expAdFlow D v t *ᵥ x)) (V D (permutationTags v) (D.co D.y₀ x)) 0 := by
  obtain ⟨Φ, a, b, h⟩ := hbMem D _ base_point_mem_domain _ base_point_mem_domain
  have i := e2_neg_coord_mul_E_eq_one ch hx
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := chart2 ch idealUnit hx
  have hC1Spec := isAutomorphismMatrix_inv c1 i'
  have d := hasDerivAt_mul_curve (D.e2 (-D.co D.y₀ x)) (E D x) (hasDerivAt_expPath_entry v) 0
  have e : (1 : SquareMatrix D.n ℂ) = D.e2 (-D.co D.y₀ x) * (expAdFlow D v 0).map ofReal * E D x + 0 := by
    rw [expPath_zero, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, i, add_zero]
  have t : Tendsto (fun t => D.e2 (-D.co D.y₀ x) * (expAdFlow D v t).map ofReal * E D x + 0) (𝓝 0) (𝓝 (1 : SquareMatrix D.n ℂ)) :=
    e ▸ d.continuousAt.tendsto
  have m := fun x hx G y a t => (((idealUnit D).2.2 x hx).2.2.2 G y a t).2.1
  refine ((((a.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 d e).const_add
    (D.co D.y₀ x)).congr_deriv ?_).congr_of_eventuallyEq ((t.eventually (h _ univ_mem)).mono fun s hs => ?_)
  · rw [hC1Spec.2, mul_assoc, i, mul_one]
    exact b _ rfl
  · have r := expPath_isGood v s
    have a1 : isAutomorphismMatrix D (D.e2 (-D.co D.y₀ x) * (expAdFlow D v s).map ofReal * E D x + 0) := by
      rw [add_zero]; exact mul_mem12 (mul_mem12 hC1Spec (isAutomorphism_map_ofReal r.1)) c1
    obtain ⟨y, -, hOneLeY, y2⟩ := hs a1
    obtain ⟨hScaledLe, b2, -⟩ := chart2 ch idealUnit hOneLeY.1
    refine (coord_eq_of_mulVec_base ch ((m _ base_point_mem_domain _ _ hScaledLe b2 _ _ c1).1 ((m _ base_point_mem_domain _ _ a1 hOneLeY _ _ c1).2 ?_)) ?_ ?_).trans (congrArg (_ + ·) y2)
    · rw [add_zero, ← mul_assoc, ← mul_assoc, i', one_mul]
      exact (m _ base_point_mem_domain _ _ c1 c2 _ _ (isAutomorphism_map_ofReal r.1)).1 (movesTo_map_ofReal2 (r.2 x hx))
    · rw [← mulVec_mulVec, exp_mulVec_basepoint_vector (pm_mulVec_coord_eq ch hOneLeY.1), mulVec_add, mulVec_smul, exp_mulVec_basepoint_vector (pm_mulVec_coord_eq ch hx), exp_mulVec_fixed_of_proj (pm_mulVec_coord_eq ch hx) (pm_mulVec_coord_eq ch hOneLeY.1),
        smul_add, add_assoc]
    · rw [mulVec_add, pm_mulVec_coord_eq ch hx, pm_mulVec_coord_eq ch hOneLeY.1]
theorem partialX_eq_diffOp (v : Vec2 D.n ℝ) (hx : x ∈ D.X) (h : DegreeCompatible φ f x) : directionalDerivative13 D k v f x = T D k (permutationTags v) φ (D.co D.y₀ x) := by
  have e : D.co D.y₀ x = D.co D.y₀ (expAdFlow D v 0 *ᵥ x) := by rw [expPath_zero, one_mulVec]
  have j : D.idx5 ((expAdFlow D v 0).map ofReal) x = 1 := by rw [expPath_zero, Matrix.map_one _ ofReal_zero ofReal_one, matrixPointMap_one ch idealUnit hx]
  refine (((((h.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (hasDerivAt_coord_expPath ch idealUnit hbMem v hx) e).fun_div
    ((hasDerivAt_factor_expPath ch idealUnit v hx).fun_pow k) (by rw [j, one_pow]; exact one_ne_zero)).congr_deriv ?_).congr_of_eventuallyEq
      (((tendsto_expPath_mulVec v hx).eventually h.2).mono fun t ht => congrArg (· / _) ht)).deriv
  simp only [j, one_pow, Function.comp, ← e, T, div_one, mul_one, ContinuousLinearMap.coe_restrictScalars']
  ring
theorem complexDeriv_eq_diffOp (hx : x ∈ D.X) (h : DegreeCompatible φ f x) : complexDirectionalOp D k Z f x = T D k Z φ (D.co D.y₀ x) := by
  rw [complexDirectionalOp, partialX_eq_diffOp ch idealUnit hbMem _ hx h, partialX_eq_diffOp ch idealUnit hbMem _ hx h, add_comm, ← T_add_smul]
  exact congrArg (T D k · φ _) ((add_comm _ _).trans (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.eq_re_add_I_im2 Z).symm)
theorem DegreeCompatible.of_complex_operator (h : DegreeCompatible φ f y) (hy : y ∈ D.X) : DegreeCompatible (T D k Z φ) (complexDirectionalOp D k Z f) y :=
  ⟨analyticAt_diffOp h.1, (h.controlled_approx_of_same_point ch hy).mono fun _ a => complexDeriv_eq_diffOp ch idealUnit hbMem a.1 a.2⟩
theorem exists_analytic_coord_transport {G : SquareMatrix D.n ℝ} (r : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D G) (hy : y ∈ D.X) : ∃ Ψ : Vec2 D.n ℂ → Vec2 D.n ℂ, AnalyticAt ℂ Ψ (D.co D.y₀ y) ∧
    ∀ᶠ x in 𝓝[D.X] y, D.co D.y₀ (G *ᵥ x) = Ψ (D.co D.y₀ x) := by
  obtain ⟨Φ, a, -, h⟩ := hbMem D _ base_point_mem_domain _ (r.2 y hy)
  have m := fun G y a t => ((idealUnit D).2.2 _ base_point_mem_domain).2.2.2 G y a t
  have c := fun x (hx : x ∈ D.X) => mul_mem12 (isAutomorphism_map_ofReal r.1) (chart2 ch idealUnit hx).1
  have t := fun x (hx : x ∈ D.X) =>
    ((m _ _ (chart2 ch idealUnit hx).1 (chart2 ch idealUnit hx).2.1).2.1 _ _ (isAutomorphism_map_ofReal r.1)).1 (movesTo_map_ofReal2 (r.2 x hx))
  have u := mul_nonsing_inv _ (c y hy).1
  have a1 : AnalyticAt ℂ (F := N.hasGraphSizeBound D.n) (fun q => (G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹ : SquareMatrix D.n ℂ))
    (D.co D.y₀ y) := (((BoundedEntries.const _).mul (HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 analyticAt_id))).mul (BoundedEntries.const _)).hAnalytic2
  have t1 : Tendsto (fun q => G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹) (𝓝 (D.co D.y₀ y)) (𝓝 1) :=
    u ▸ a1.continuousAt.tendsto
  refine ⟨_, a.comp_of_eq a1 u, ?_⟩
  filter_upwards [(t1.comp (tendsto_coord_nhdsWithin ch hy)).eventually (h _ univ_mem), self_mem_nhdsWithin] with x q hx
  have a2 := mul_mem12 (c x hx) (isAutomorphismMatrix_inv (c y hy) u)
  obtain ⟨y', -, b2, hY2Prop⟩ := q a2
  have hCostLeSize := ((m _ _ (c y hy) (t y hy)).2.1 _ _ a2).1 b2
  rw [nonsing_inv_mul_cancel_right _ _ (c y hy).1] at hCostLeSize
  exact (m _ _ (c x hx) (t x hx)).1 _ hCostLeSize ▸ hY2Prop

end PureShimura2.scaleFactor5.ChartVectorFieldCalculus
