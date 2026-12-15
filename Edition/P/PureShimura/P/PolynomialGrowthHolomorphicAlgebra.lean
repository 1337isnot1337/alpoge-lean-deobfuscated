/- Reading edition
Shows holomorphic functions of polynomial growth form a subalgebra stable under quotients,
uniform limits and arithmetic actions, and that matrix point maps belong to it.
-/

import P.PureShimura.P.ProjectorLiftDeterminantCocycle
import P.PureShimura.C.CoreStatementsAndTheirImplications
import P.SpecialSubvarieties.A.AnalyticityFromSlicesAndDomainCharts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.P
open Matrix Complex Filter Topology Metric HermitianTransfer.B
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange PeriodCoordinateTopology)
variable {D : Datum2} {f f' : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {γ δ : IntGL D.n}

theorem one_le_one_add_norm3 (y : Vec2 D.n ℝ) : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
theorem mem_polynomialGrowth_of_eqOn (h : f ∈ D.polynomialGrowthFunctions) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.polynomialGrowthFunctions :=
  let ⟨⟨φ, a, b⟩, C, k, c⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
theorem holomorphic_div_pow (h : D.IsHolomorphicAtIdentity f) (h' : D.IsHolomorphicAtIdentity f') (z : ∀ y ∈ D.X, f' y ≠ 0) (k : ℕ) : D.IsHolomorphicAtIdentity fun y => f y / f' y ^ k :=
  let ⟨φ, a, b⟩ := h; let ⟨ψ, a', b'⟩ := h'
  ⟨fun ξ => φ ξ * (ψ ξ ^ k)⁻¹, a.mul ((a'.pow k).inv (by rintro _ ⟨y, hy, rfl⟩; exact pow_ne_zero k (b' y hy ▸ z y hy))),
    fun y hy => by simp only [b y hy, b' y hy, div_eq_mul_inv]⟩
theorem holomorphic_sum {ι : Type} {F : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i, D.IsHolomorphicAtIdentity (F i)) (s : Finset ι) : D.IsHolomorphicAtIdentity fun y => ∑ i ∈ s, F i y := by
  choose φ a b using h
  exact ⟨fun ξ => ∑ i ∈ s, φ i ξ, DifferentiableOn.fun_sum fun i _ => a i,
    fun y hy => Finset.sum_congr rfl fun i _ => b i y hy⟩

variable (D) in
def relMatrix : Subalgebra ℂ (Vec2 D.n ℝ → ℂ) where
  carrier := D.polynomialGrowthFunctions
  mul_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩, C * C', k + k', fun y hy => by
      rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul (c y hy) (c' y hy) (norm_nonneg _) ((norm_nonneg _).trans (c y hy))⟩
  add_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩, |C| + |C'|, k + k', fun y hy => by
      rw [add_mul]
      exact norm_add_le_of_le ((c y hy).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (one_le_one_add_norm3 y) le_self_add)
        (by positivity) (abs_nonneg _))) ((c' y hy).trans (mul_le_mul (le_abs_self C')
          (pow_le_pow_right₀ (one_le_one_add_norm3 y) le_add_self) (by positivity) (abs_nonneg _)))⟩
  algebraMap_mem' := fun r => ⟨⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩, ‖r‖, 0, fun _ _ => by simp⟩

def entrywiseIn (F : Vec2 D.n ℝ → SquareMatrix D.n ℂ) : Prop := ∀ i j, (fun y => F y i j) ∈ relMatrix D
section
variable {F F' : Vec2 D.n ℝ → SquareMatrix D.n ℂ}
theorem adjustedPlaceLogSum {ι : Type} (s : Finset ι) {u : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i, u i ∈ relMatrix D) : (fun y => ∑ i ∈ s, u i y) ∈ relMatrix D :=
  Finset.sum_fn s u ▸ sum_mem fun i _ => h i
theorem entrywiseIn.const (A : SquareMatrix D.n ℂ) : entrywiseIn fun _ => A := fun i j => (relMatrix D).algebraMap_mem (A i j)
theorem entrywiseIn.add (h : entrywiseIn F) (h' : entrywiseIn F') : entrywiseIn fun y => F y + F' y := fun i j => add_mem (h i j) (h' i j)
theorem entrywiseIn.smul (h : entrywiseIn F) (c : ℂ) : entrywiseIn fun y => c • F y := fun i j => (relMatrix D).smul_mem (h i j) c
theorem entrywiseIn.mul (h : entrywiseIn F) (h' : entrywiseIn F') : entrywiseIn fun y => F y * F' y := fun i j =>
  adjustedPlaceLogSum Finset.univ fun k => mul_mem (h i k) (h' k j)
theorem entrywiseIn.det (h : entrywiseIn F) : (fun y => (F y).det) ∈ relMatrix D := by
  simp only [det_apply']
  exact adjustedPlaceLogSum _ fun σ => mul_mem ((relMatrix D).algebraMap_mem _)
    (Finset.prod_fn Finset.univ (fun i y => F y (σ i) i) ▸ prod_mem fun i _ => h _ _)
end

theorem holomorphic_iff_chart (c : ThetaCoordinateChange D) : D.IsHolomorphicAtIdentity f ↔ DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v hWitness => by
      rw [← (c.bij.2 _ (c.bij.1 v hWitness).1).2.2, (c.bij.1 v hWitness).2]
    exact (a.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v hWitness => ⟨_, (c.bij.1 v hWitness).1, e v hWitness⟩).congr
      fun v hWitness => (b _ (c.bij.1 v hWitness).1).trans (congrArg φ (e v hWitness))
  · obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = c.cd y := fun y hy => by
      rw [← (c.bij.2 y hy).2.2]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (c.pt (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.bij.2 y hy).1), fun y hy => by simp only [e' y hy, (c.bij.2 y hy).2.1]⟩
theorem continuousOn_of_holomorphic2 (c : ThetaCoordinateChange D) (h : D.IsHolomorphicAtIdentity f) : ContinuousOn f D.X :=
  ((((holomorphic_iff_chart c).1 h).continuousOn.comp c.hAnalytic2.2 fun y hy => (c.bij.2 y hy).1)).congr
    fun y hy => congrArg f (c.bij.2 y hy).2.1.symm
theorem controlled_approx_of_same_point (c : ThetaCoordinateChange D) {v : Fin c.N → ℂ} (hWitness : v ∈ c.Ω) : ∃ r > 0, ball v r ⊆ c.Ω ∧ ∃ K ⊆ D.X, IsCompact K ∧
    ball v r ⊆ c.pt ⁻¹' K := by
  obtain ⟨r, p, s⟩ := nhds_basis_closedBall.mem_iff.1 (c.op.1.mem_nhds hWitness)
  exact ⟨r, p, ball_subset_closedBall.trans s, _, by rintro _ ⟨w, h, rfl⟩; exact (c.bij.1 w (s h)).1,
    (isCompact_closedBall v r).image_of_continuousOn (c.hAnalytic2.1.continuousOn.mono s),
    fun w h => ⟨w, ball_subset_closedBall h, rfl⟩⟩
theorem holomorphic_of_tendstoUniformlyOn_compact (c : ThetaCoordinateChange D) {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i, D.IsHolomorphicAtIdentity (F i))
    (u : ∀ K ⊆ D.X, IsCompact K → TendstoUniformlyOn F f l K) : D.IsHolomorphicAtIdentity f := (holomorphic_iff_chart c).2 fun v hWitness => by
  obtain ⟨r, p, s, K, hApproxCond, hApproxAux, hApproxBound⟩ := controlled_approx_of_same_point c hWitness
  have t := ((u K hApproxCond hApproxAux).comp c.pt).mono hApproxBound
  have d := fun i => ((holomorphic_iff_chart c).1 (h i)).mono s
  exact (HermitianTransfer.DomainAnalyticity.analytic_at_of_separate_diff p (t.continuousOn (Frequently.of_forall fun i => (d i).continuousOn)) fun x hx j =>
    ((t.comp (Function.update x j)).mono fun w hw => HermitianTransfer.DomainAnalyticity.hRowEq hx hw).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => HermitianTransfer.DomainAnalyticity.joinedRays (d i) hx j) isOpen_ball).differentiableAt.differentiableWithinAt

theorem arithmeticAction_mem_of_terms (h : IsAut2 D.L D.y₀ γ) (hy : y ∈ D.X) : act2 γ y ∈ D.X := h.2.subset ⟨y, hy, rfl⟩
theorem arithmeticAction_mul_apply (γ δ : IntGL D.n) (y : Vec2 D.n ℝ) : act2 (γ * δ) y = act2 γ (act2 δ y) :=
  (congrArg (· *ᵥ y) (cast_integral_matrix_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem arithmeticAction_one_apply (y : Vec2 D.n ℝ) : act2 (1 : IntGL D.n) y = y := (congrArg (· *ᵥ y) cast_integral_matrix_one).trans (one_mulVec y)
theorem action_mul6 (γ δ : IntGL D.n) : domainActionMatrix D (γ * δ) = domainActionMatrix D γ * domainActionMatrix D δ := cast_integral_matrix_mul γ δ
theorem polyGrowth_comp_arithmeticAction (c : ThetaCoordinateChange D) (h : IsAut2 D.L D.y₀ γ) (m : f ∈ D.polynomialGrowthFunctions) : (fun y => f (act2 γ y)) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (hWitness : v ∈ c.Ω) => c.bij.2 _ (arithmeticAction_mem_of_terms h (c.bij.1 v hWitness).1)
  obtain ⟨A, p, e⟩ := (hgZero2 ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(holomorphic_iff_chart c).2 ((((holomorphic_iff_chart c).1 a).comp (c.holomorphic γ h).differentiableOn fun v hWitness => (mm v hWitness).1).congr
    fun v hWitness => congrArg f (mm v hWitness).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (arithmeticAction_mem_of_terms h hy)).trans ?_⟩
  have : ‖act2 γ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

variable (cn : ProjectiveThetaImageInvariance)
include cn
theorem hEMeasurable : entrywiseIn (E D) := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have a : entrywiseIn fun y => ad D.L ℂ (D.co D.y₀ y) := fun p q => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact adjustedPlaceLogSum _ fun i => mul_mem (a := fun y => D.co D.y₀ y i) ⟨⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn,
      fun _ _ => rfl⟩, C, 0, fun y hy => by
        rw [pow_zero, mul_one]; exact (norm_le_pi_norm _ i).trans (h y hy).2.2.2.2⟩ ((relMatrix D).algebraMap_mem _)
  have := ((entrywiseIn.const 1).add a).add ((a.mul a).smul 2⁻¹)
  simp only [← sq] at this
  exact this
theorem matrixPointMap_mem_polyGrowth (g : SquareMatrix D.n ℂ) : D.idx5 g ∈ D.polynomialGrowthFunctions :=
  ((((entrywiseIn.const _).mul (hEMeasurable cn)).mul (entrywiseIn.const _)).add (entrywiseIn.const _)).det
theorem finite_coord_valuations_below_one (h : IsAut2 D.L D.y₀ γ) (hy : y ∈ D.X) : D.idx5 (domainActionMatrix D γ) y ≠ 0 ∧
    (∀ g, D.idx5 (g * domainActionMatrix D γ) y = D.idx5 g (act2 γ y) * D.idx5 (domainActionMatrix D γ) y) ∧
      blockMinGram D (act2 γ y) * ‖D.idx5 (domainActionMatrix D γ) y‖ ^ 2 = blockMinGram D y := by
  obtain ⟨a, b, c⟩ := (cn D).1 _ (integral_automorph_props h).1 y hy _ ((integral_automorph_props h).2.2 y hy)
  rw [show (domainActionMatrix D γ).map star = domainActionMatrix D γ from Matrix.ext fun _ _ => star_intCast _,
    nonsing_inv_mul_cancel_right _ _ (integral_automorph_props h).1.1] at c
  exact ⟨a, b, c⟩
theorem matrixPointMap_one (hy : y ∈ D.X) : D.idx5 1 y = 1 := by
  obtain ⟨a, b, -⟩ := (cn D).1 1 ⟨by simp, by simp⟩ y hy y ⟨hy, by simp⟩
  exact mul_left_cancel₀ a (by rw [← b, mul_one, mul_one])

theorem automorphic_forms_closure_holds (height_bound_of_offdiag : PeriodCoordinateTopology) (lv : F.CanonicalHeights2) : automorphicFormsClosure := fun D => by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have m : ∀ γ k f, IsAut2 D.L D.y₀ γ → f ∈ D.polynomialGrowthFunctions → certificateBoxes D γ k f ∈ D.polynomialGrowthFunctions := fun γ k f h m =>
    mem_polynomialGrowth_of_eqOn (polyGrowth_comp_arithmeticAction c h ((relMatrix D).mul_mem m ((relMatrix D).pow_mem (matrixPointMap_mem_polyGrowth cn (domainActionMatrix D γ⁻¹)) k))) fun y hy => by
      have e := (finite_coord_valuations_below_one cn h hy).2.1 (domainActionMatrix D γ⁻¹)
      rw [show domainActionMatrix D γ⁻¹ * domainActionMatrix D γ = 1 from (cast_integral_matrix_inv_products γ).2, matrixPointMap_one cn hy] at e
      rw [certificateBoxes, div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
  refine ⟨⟨relMatrix D, fun _ => Iff.rfl⟩, matrixPointMap_mem_polyGrowth cn, fun γ k f h => ⟨m γ k f h, fun M a => ⟨m γ k f h a.1, fun δ b y hy => ?_⟩,
    fun ⟨C, a⟩ => ⟨C, fun y hy => le_of_eq_of_le ?_ (a _ (arithmeticAction_mem_of_terms h hy))⟩⟩⟩
  · obtain ⟨hDeltaCond, hDeltaDvd⟩ := ((lv D M).1 δ).1 b
    have i := fun β hβ => ((lv D 1).1 β).2 ⟨hβ, fun _ _ => one_dvd _⟩
    have e := a.2 (γ * δ * γ⁻¹) (((lv D M).1 _).2 ⟨(((lv D 1).1 _).1 (mul_mem (mul_mem (i γ h) (i δ hDeltaCond)) (inv_mem (i γ h)))).1,
      fun p q => by
        rw [show (γ * δ * γ⁻¹).1 - 1 = γ.1 * (δ.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl]
        simp only [Matrix.mul_apply]
        exact Finset.dvd_sum fun r _ => (Finset.dvd_sum fun s _ => (hDeltaDvd s r).mul_left _).mul_right _⟩) _ (arithmeticAction_mem_of_terms h hy)
    have e1 := (finite_coord_valuations_below_one cn h hy).2.1 (domainActionMatrix D (γ * δ * γ⁻¹))
    rw [← action_mul6, inv_mul_cancel_right, action_mul6, (finite_coord_valuations_below_one cn hDeltaCond hy).2.1] at e1
    rw [← arithmeticAction_mul_apply, inv_mul_cancel_right, arithmeticAction_mul_apply, ← domainActionMatrix] at e
    rw [certificateBoxes, certificateBoxes, e, ← domainActionMatrix, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (finite_coord_valuations_below_one cn h (arithmeticAction_mem_of_terms hDeltaCond hy)).1)
      (pow_ne_zero _ (finite_coord_valuations_below_one cn h hy).1), mul_right_comm, ← mul_pow, ← e1, mul_pow]
    ring
  · have := norm_ne_zero_iff.2 (finite_coord_valuations_below_one cn h hy).1
    rw [certificateBoxes, norm_div, norm_pow, ← (finite_coord_valuations_below_one cn h hy).2.2]
    field_simp
    ring

end PureShimura2.EntrywiseAnalyticAt.P
