/- Reading edition
Rewrites constraint evaluation as polynomial evaluation, shows separable defining
polynomials are nonzero with nonvanishing derivative at roots, and assembles these with
analytic germ independence to prove the implicit data hypothesis.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

private lemma evalConstraint_eq {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ)
    (y : ℂ) : polyEvalAt P w y = Polynomial.eval₂RingHom (MvPolynomial.eval w) y P := by
  simp [polyEvalAt, Polynomial.eval_map]

private lemma evalConstraint_rename_inl {d1 d2 : Type} (P : Polynomial (MvPolynomial d1 ℂ))
    (w : d1 ⊕ d2 → ℂ) (y : ℂ) :
    polyEvalAt (P.map (MvPolynomial.rename Sum.inl).toRingHom) w y = polyEvalAt P (fun i => w (.inl i)) y := by
  simp only [polyEvalAt, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => MvPolynomial.eval_rename _ _ _

private lemma isAlgebraicOver_inl {E d1 d2 : Type} {D : Set E} {a : E → d1 ⊕ d2 → ℂ} {φ : E → ℂ}
    (h : isAlgebraicOver D (fun w i => a w (.inl i)) φ) : isAlgebraicOver D a φ := by
  obtain ⟨P, hP, hz⟩ := h
  refine ⟨P.map (MvPolynomial.rename Sum.inl).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 hP
  · rw [evalConstraint_rename_inl]
    exact hz w hw

private lemma evalConstraint_of_dvd_pow {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (hd : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (h : polyEvalAt P w y = 0) : polyEvalAt R w y = 0 := by
  rw [evalConstraint_eq] at h ⊢
  have := map_dvd (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) hd
  rw [h, map_pow, zero_dvd_iff] at this
  exact (pow_eq_zero_iff hn.ne').1 this

private lemma poly_ne_zero2 {d ι : Type} (Q : DefiningMatrices d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h0
  have := Q.lc j
  rw [h0, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

private lemma deriv_ne_zero {d ι : Type} (Q : DefiningMatrices d ι) (j : ι) {w : d → ℂ} {y : ℂ}
    (hw : MvPolynomial.eval w Q.h ≠ 0) (hy : polyEvalAt (Q.P j) w y = 0) :
    polyEvalAt (Polynomial.derivative (Q.P j)) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Q.sep j
  intro h0
  apply hw
  rw [evalConstraint_eq] at hy h0
  have := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) huv
  rw [map_add, map_mul, map_mul, hy, h0, mul_zero, mul_zero, add_zero] at this
  simpa using this.symm

private def DefiningMatrices.comp {d ι κ : Type} (Q : DefiningMatrices d ι) (f : κ → ι) : DefiningMatrices d κ where
  P j := Q.P (f j)
  h := Q.h
  ne := Q.ne
  lc j := Q.lc (f j)
  sep j := Q.sep (f j)

private lemma exists_good_point {d : Type} [Fintype d] {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℂ → d → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 ρ)) (hG : ∀ u ∈ ball (0 : ℂ) ρ, isAlgIndependentGerm u a)
    {h : MvPolynomial d ℂ} (hh : h ≠ 0) (i0 : d) :
    ∃ u1 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a u1) h ≠ 0 ∧ deriv (fun t => a t i0) u1 ≠ 0 := by
  obtain ⟨ua, hua, hEvalNe⟩ : ∃ ua ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a ua) h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (hG 0 (mem_ball_self hρ) h (Filter.mem_of_superset (ball_mem_nhds 0 hρ) hc))
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (a u) h) ua :=
    (MvPolynomial.continuous_eval h).continuousAt.comp (ha ua hua).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_ne hEvalNe).and (isOpen_ball.mem_nhds hua))
  by_contra hc
  push Not at hc
  have hconst : ∀ u ∈ ball ua r, a u i0 = a ua i0 := fun u hu =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ua r).isPreconnected
      (fun v hWitness => ((analyticAt_pi_iff.1 (ha v (hball v hWitness).2)) i0).differentiableAt.differentiableWithinAt)
      (fun v hWitness => hc v (hball v hWitness).2 (hball v hWitness).1) hu (mem_ball_self hr)
  have h0 := hG ua hua (MvPolynomial.X i0 - MvPolynomial.C (a ua i0)) (by
    filter_upwards [ball_mem_nhds ua hr] with u hu
    simp [hconst u hu])
  have h1 := congrArg (MvPolynomial.eval fun _ => a ua i0 + 1) h0
  simp at h1

theorem analytic_uniformization4 : ImplicitDataFromInputs := by
  intro hCNonneg hN1 hLocalInverse g m d1 d2 _ _ _ U v1 C α ρ a hP
  let φ : archimedeanSum g ⊕ (m ⊕ hNLeMul3 g × hNLeMul3 g) → ℂ → ℂ := fun j u =>
    Sum.elim (α u) (Sum.elim (U.x (α u)) fun e => C.G (α u) e.1 e.2) j
  have halg : ∀ j, isAlgebraicOver (ball 0 ρ) a (φ j) := by
    rintro (p | j | e)
    · exact isAlgebraicOver_inl (hP.coordAnalytic p)
    · exact isAlgebraicOver_inl (hP.exists_poly_eval_ne_zero j)
    · exact hP.analytic_entries e.1 e.2
  choose P hP0 hPz using halg
  obtain ⟨Q, hQ⟩ := hLocalInverse (d1 ⊕ d2) (archimedeanSum g ⊕ (m ⊕ hNLeMul3 g × hNLeMul3 g)) P hP0
  choose n hn hdvd using hQ
  have hQz : ∀ j, ∀ u ∈ ball (0 : ℂ) ρ, polyEvalAt (Q.P j) (a u) (φ j u) = 0 := fun j u hu =>
    evalConstraint_of_dvd_pow (hn j) (hdvd j) (hPz j u hu)
  have hG : ∀ u ∈ ball (0 : ℂ) ρ, isAlgIndependentGerm u a :=
    (hN1 (d1 ⊕ d2)).2 _ a (convex_ball 0 ρ).isPreconnected hP.analyticOnNhd_of_differentiableOn hP.ind
  obtain ⟨i0⟩ := hP.ne
  obtain ⟨u1, hu1, hU1Spec, hU1Aux⟩ :=
    exists_good_point hP.pos hP.analyticOnNhd_of_differentiableOn hG Q.ne (.inl i0)
  have hLocalSolution : ∀ j, ∃ y : (d1 ⊕ d2 → ℂ) → ℂ, AnalyticAt ℂ y (a u1) ∧ y (a u1) = φ j u1 ∧
      (∀ᶠ w in 𝓝 (a u1), polyEvalAt (Q.P j) w (y w) = 0) ∧
      ∀ᶠ q in 𝓝 (a u1, φ j u1), polyEvalAt (Q.P j) q.1 q.2 = 0 → q.2 = y q.1 := fun j =>
    hCNonneg (d1 ⊕ d2) (Q.P j) (a u1) (φ j u1) (hQz j u1 hu1)
      (deriv_ne_zero Q j hU1Spec (hQz j u1 hu1))
  choose y hAnalytic38 _ hyz hY2 using hLocalSolution
  have hEventuallyNe : ∀ᶠ w in 𝓝 (a u1), MvPolynomial.eval w Q.h ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (y j) w ∧ polyEvalAt (Q.P j) w (y j w) = 0 :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hU1Spec).and
      (Filter.eventually_all.2 fun j => (hAnalytic38 j).eventually_analyticAt.and (hyz j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hEventuallyNe
  have hφc : ∀ j, ContinuousAt (φ j) u1 := by
    have hAlphaCont : ContinuousAt α u1 := (hP.analytic u1 hu1).continuousAt
    have hW : α u1 ∈ C.W := hP.mem hu1
    rintro (p | j | e)
    · exact (continuous_apply p).continuousAt.comp hAlphaCont
    · exact ((analyticAt_pi_iff.1 (U.hAnalytic2 _ (C.sub hW))) j).continuousAt.comp hAlphaCont
    · have hGCont : ContinuousAt (fun v => C.G v e.1 e.2) (α u1) := by
        simp only [LocalChartModel.G, Matrix.smul_apply, smul_eq_mul]
        exact ((C.analytic2 _ hW).continuousAt.inv₀ (C.ne _ hW).1).mul
          (C.entryAnalytic e.1 e.2 _ (C.sub hW)).continuousAt
      exact hGCont.comp hAlphaCont
  have hEventuallyEq : ∀ j, ∀ᶠ u in 𝓝 u1, φ j u = y j (a u) := by
    intro j
    have ht : Tendsto (fun u => (a u, φ j u)) (𝓝 u1) (𝓝 (a u1, φ j u1)) :=
      ((hP.analyticOnNhd_of_differentiableOn u1 hu1).continuousAt.prodMk (hφc j)).tendsto
    filter_upwards [ht.eventually (hY2 j), isOpen_ball.mem_nhds hu1] with u hu hu'
    exact hu (hQz j u hu')
  have hderiv : ContinuousAt (deriv fun t => a t (.inl i0)) u1 :=
    ((analyticAt_pi_iff.1 (hP.analyticOnNhd_of_differentiableOn u1 hu1)) (.inl i0)).deriv.continuousAt
  have hΔ : ∀ᶠ u in 𝓝 u1, u ∈ ball (0 : ℂ) ρ ∧ a u ∈ ball (a u1) ε ∧
      deriv (fun t => a t (.inl i0)) u ≠ 0 ∧ ∀ j, φ j u = y j (a u) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hu1)
      (((hP.analyticOnNhd_of_differentiableOn u1 hu1).continuousAt.tendsto.eventually_mem (ball_mem_nhds _ hε)).and
        ((hderiv.eventually_ne hU1Aux).and (Filter.eventually_all.2 hEventuallyEq)))
  obtain ⟨δ, hδ, hBallSpec⟩ := Metric.eventually_nhds_iff_ball.1 hΔ
  refine ⟨{
    Δ := ball u1 δ
    D := ball (a u1) ε
    Q := DefiningMatrices.comp Q Sum.inr
    σ := fun w p => y (.inl p) w
    ξ := fun w j => y (.inr (.inl j)) w
    hgZero2 := fun w => Matrix.of fun i k => y (.inr (.inr (i, k))) w
    arithmetic_action_preserves_curve :=
      { isOpenDomain := isOpen_ball
        conv := convex_ball _ _
        isOpen := isOpen_ball
        ne := ⟨u1, mem_ball_self hδ⟩
        hAnalytic2 := fun u hu => hP.analyticOnNhd_of_differentiableOn u (hBallSpec u hu).1
        maps := fun u hu => (hBallSpec u hu).2.1
        ind := fun u hu => hG u (hBallSpec u hu).1 }
    sub := fun u hu => (hBallSpec u hu).1
    sigma_equivariant := fun u hu => ⟨i0, (hBallSpec u hu).2.2.1⟩
    hAnalyticLeft := fun w hw => analyticAt_pi_iff.2 fun p => ((hball w hw).2 (.inl p)).1
    hAnalyticMiddle := fun w hw => analyticAt_pi_iff.2 fun j => ((hball w hw).2 (.inr (.inl j))).1
    coeff_mem6 := fun i k w hw => ((hball w hw).2 (.inr (.inr (i, k)))).1
    hPolynomialLeft := fun p => ⟨Q.P (.inl p), poly_ne_zero2 Q _, fun w hw => ((hball w hw).2 (.inl p)).2⟩
    frameEquations := fun w hw => ⟨(hball w hw).1, ?_⟩
    val := fun u hu => ?_ }⟩
  · rintro (j | e)
    · exact ((hball w hw).2 (.inr (.inl j))).2
    · exact ((hball w hw).2 (.inr (.inr e))).2
  · have h := (hBallSpec u hu).2.2.2
    refine ⟨funext fun p => (h (.inl p)).symm, funext fun j => (h (.inr (.inl j))).symm, ?_⟩
    ext i k
    exact (h (.inr (.inr (i, k)))).symm

end PureShimura2.FunctionalTranscendence
