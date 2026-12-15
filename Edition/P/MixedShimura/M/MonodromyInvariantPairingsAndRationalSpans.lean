/- Reading edition
Develops trace pairings, integer-to-real matrix casts and rational spans, shows
monodromy-span elements annihilate invariant vectors and preserve pairings, and derives
invariant centre and functional bound statements from supplied inputs.
-/

import Mathlib
import P.MixedShimura.H.HolomorphicCompositionAndRepresentationProjection
import P.MixedShimura.U.UpperHalfPlaneMatrixGrowthEstimates
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
variable {G g r : ℕ}

theorem hodge_trace_pairing_eq_trace (H : MatrixFamily g ℝ) (x y : IsPowerProductForm g r ℝ) : hodgeTracePairing H x y = (xᵀ * (H * y)).trace := by rw [hodgeTracePairing, Matrix.mul_assoc]

theorem sublinear_of_sq_le_mul {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ upperHalf, φ u ^ 2 ≤ C * ackermannBound2 u) : IsSublinearGrowth φ := fun ε hε => by
  refine ⟨max 1 (5 * |C| / ε ^ 2), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have hu : u ∈ upperHalf := zero_lt_one.trans_le a1
  have a3 : ackermannBound2 u ≤ 5 * u.im := by
    rw [ackermannBound2, div_le_iff₀ hu, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im]
    nlinarith [abs_le.1 hx]
  have hMulLe := mul_le_mul (le_abs_self C) a3 (zero_le_one.trans (one_le_half_plane_factor hu)) (abs_nonneg C)
  exact le_of_sq_le_sq_nonneg3 (by nlinarith [h u hu]) (by positivity)
where le_of_sq_le_sq_nonneg3 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem locally_const_imp_zero {f : ℂ → ℝ} {u : ℂ} {c : ℝ} (h : ∀ᶠ z in 𝓝 u, f z = c) : laplacian2 f u = 0 := by
  have hz : ∀ s : ℂ, (fun z => fderiv ℝ f z s) =ᶠ[𝓝 u] fun _ => 0 := fun s =>
    (Filter.EventuallyEq.fderiv (𝕜 := ℝ) (f := fun _ => c) h).mono fun z hz => by simp [hz]
  rw [laplacian2, (hz 1).fderiv_eq, (hz I).fderiv_eq]
  simp

theorem orthProj_le {H : MatrixFamily g ℝ} (hH : H.PosDef) (P : IsPowerProductForm g r ℝ →ₗ[ℝ] IsPowerProductForm g r ℝ) (h1 : ∀ x, P (P x) = P x)
    (h2 : ∀ x y, hodgeTracePairing H (P x) y = hodgeTracePairing H x (P y)) (x : IsPowerProductForm g r ℝ) : hodgeTracePairing H (x - P x) (x - P x) ≤ hodgeTracePairing H x x := by
  have a1 := h2 x (P x)
  have a2 := h2 x x
  have a3 := (trace_form_nonneg_definite hH (P x)).1
  simp only [hodge_trace_pairing_eq_trace, h1, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at *
  linarith

theorem cast_matrix_mul2 (R : Type) [CommRing R] (γ δ : SubFamily g) : repMatrix R (γ * δ) = repMatrix R γ * repMatrix R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem cast_matrix_one2 (R : Type) [CommRing R] : repMatrix R (1 : SubFamily g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem real_matrix_cast_mul (γ : SubFamily g) (x : IsPowerProductForm g r ℚ) : realMatrix (repMatrix ℚ γ * x) = repMatrix ℝ γ * realMatrix x := by
  ext i j
  simp [realMatrix, repMatrix, Matrix.mul_apply]
theorem real_matrix_sub {m n : Type} (x y : Matrix m n ℚ) : realMatrix (x - y) = realMatrix x - realMatrix y := by
  ext i j
  simp [realMatrix]
theorem real_matrix_add {m n : Type} (x y : Matrix m n ℚ) : realMatrix (x + y) = realMatrix x + realMatrix y := by
  ext i j
  simp [realMatrix]
theorem cast_smul4 {m n : Type} (c : ℚ) (x : Matrix m n ℚ) : realMatrix (c • x) = (c : ℝ) • realMatrix x := by
  ext i j
  simp [realMatrix]
theorem real_matrix_mem_rational_span {m n : Type} {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : realMatrix x ∈ baseChangeSubmodule ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem map_mem_of_span {m n V : Type} [AddCommGroup V] [Module ℝ V] {K : Submodule ℚ (Matrix m n ℚ)} (N : Submodule ℝ V)
    (T : Matrix m n ℝ →ₗ[ℝ] V) (h : ∀ x ∈ K, T (realMatrix x) ∈ N) : ∀ x ∈ baseChangeSubmodule ℝ K, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem monodromy_span_kills_invariant {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℝ V] {π : Γ →* SubFamily g} {a : MatrixFamily g ℝ} (h : InMonodromySpan π ℝ a)
    (χ : IsPowerProductForm g r ℝ →ₗ[ℝ] V) {x : IsPowerProductForm g r ℝ} (hx : ∀ γ, χ (repMatrix ℝ (π γ) * x) = χ x) : χ (a * x) = 0 := by
  obtain ⟨s, t, rfl, -⟩ := h
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, map_sum, map_smul, map_sub, hx,
    sub_self, smul_zero, Finset.sum_const_zero]
theorem pairing_eq_of_monodromy_span {Γ : Type} [Group Γ] {π : Γ →* SubFamily g} {v v' : Point3 g} (h : InMonodromySpan π ℝ (imagPartMatrix v - imagPartMatrix v'))
    {x : IsPowerProductForm g r ℝ} (hx : ∀ γ, repMatrix ℝ (π γ) * x = x) : hodgeTracePairing (hodgeMatrix v) x x = hodgeTracePairing (hodgeMatrix v') x x := by
  have := monodromy_span_kills_invariant h LinearMap.id hx
  rw [LinearMap.id_apply, Matrix.sub_mul, sub_eq_zero] at this
  simp only [hodge_trace_pairing_eq_trace, hodgeMatrix, Matrix.neg_mul, Matrix.mul_assoc, this]

section
variable {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)} {Γ : Subgroup (SubFamily G)}
  (X : MixedPeriodModel h S Γ g r)
theorem v_s_analytic_on : matrixAnalyticOn ℝ (fun p : ParameterFiberPair G d e => X.v p.2.1) S ∧ matrixAnalyticOn ℝ (fun p : ParameterFiberPair G d e => X.s₁ p.2.1) S ∧
    matrixAnalyticOn ℝ (fun p : ParameterFiberPair G d e => X.s₂ p.2.1) S :=
  have a : ∀ p : ParameterFiberPair G d e, AnalyticAt ℂ (fun p : ParameterFiberPair G d e => p.2.1) p := fun _ => analyticAt_fst.comp analyticAt_snd
  ⟨fun i j p hp => analytic_comp_holomorphic (X.ran p hp).1 (a p) rfl i j p rfl,
    fun i j p hp => analytic_comp_holomorphic (X.ran p hp).2.1 (a p) rfl i j p rfl,
    fun i j p hp => analytic_comp_holomorphic (X.ran p hp).2.2.1 (a p) rfl i j p rfl⟩
theorem deriv_I_direction_relations {β : ℂ → ParameterFiberPair G d e} {u : ℂ} (hβ : AnalyticAt ℂ β u) (hu : β u ∈ S) (w : ℂ) :
    hNoPrimeFactor ℝ (fun t => X.v (β t).2.1) u (I * w) = -(imagPartMatrix (X.pr (β u).2.1) * hNoPrimeFactor ℝ (fun t => X.v (β t).2.1) u w) ∧
    hNoPrimeFactor ℝ (fun t => X.s₂ (β t).2.1) u (I * w) = hNoPrimeFactor ℝ (fun t => X.s₁ (β t).2.1) u w -
      (2 : ℝ)⁻¹ • scaledBoxBudget (X.v (β u).2.1) (hNoPrimeFactor ℝ (fun t => X.v (β t).2.1) u w) := by
  have a : AnalyticAt ℂ (fun t => (β t).2.1) u := analyticAt_fst.comp (analyticAt_snd.comp hβ)
  obtain ⟨h1, h2, h3, -⟩ := X.ran _ hu
  rw [(deriv_comp_holomorphic h1 a rfl w).1, (deriv_comp_holomorphic h1 a rfl w).2, (deriv_comp_holomorphic h2 a rfl w).1, (deriv_comp_holomorphic h3 a rfl w).2]
  exact X.cr _ hu _
end

theorem invariant_center_from_inputs : InvariantCenterFromInputs := by
  intro u1 hFirstCond hCubic hEstimate hConnLift sq hDist exists_component_poly G g r d e _ _ h S Γ hc hconn X K hK hb
  obtain ⟨P, p1, p2, hStep16, hComponent13⟩ := exists_component_poly G g r d e h S Γ hc hconn X K hK
  let Q : IsPowerProductForm g r ℝ →ₗ[ℝ] IsPowerProductForm g r ℝ := LinearMap.id - P
  have hQ : ∀ x, Q x = x - P x := fun _ => rfl
  let T : IsPowerProductForm g r ℝ →ₗ[ℝ] IsPowerProductForm g r ℝ :=
    { toFun := fun z => of fun i j => hodgeTracePairing (Matrix.J (Fin g) ℝ) (Q (single i j 1)) z
      map_add' := fun x y => by ext i j; simp [hodgeTracePairing, Matrix.mul_add]
      map_smul' := fun c x => by ext i j; simp [hodgeTracePairing] }
  have hT : ∀ p ∈ S, ∀ x, hodgeMatrix (X.pr p.2.1) * Q x = T (-(imagPartMatrix (X.pr p.2.1) * x)) := fun p hp x => by
    ext i j
    have h1 := hComponent13 p hp (single i j 1) x
    have h2 : (hodgeMatrix (X.pr p.2.1) * Q x) i j = hodgeTracePairing (hodgeMatrix (X.pr p.2.1)) (single i j 1) (Q x) := by
      rw [hodge_trace_pairing_eq_trace, transpose_single, trace_single_mul, one_smul]
    rw [h2]
    show _ = hodgeTracePairing _ _ _
    simp only [hQ, hodge_trace_pairing_eq_trace, hodgeMatrix, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.neg_mul,
      Matrix.mul_neg, trace_neg, Matrix.mul_assoc] at h1 ⊢
    linarith
  have hpos : ∀ p ∈ S, (hodgeMatrix (X.pr p.2.1)).PosDef := fun p hp => (hFirstCond g _ (X.hAnalytic2 p hp).2).2.1.2.2
  have hPrFirst := (v_s_analytic_on X).1
  have hHolom : matrixAnalyticOn ℝ (fun p : ParameterFiberPair G d e => imagPartMatrix (X.pr p.2.1)) S := fun i j p hp =>
    analytic_comp_holomorphic (hCubic g).2.1 (pr_analyticAt X.toPeriodicAnalyticData hp) (X.hAnalytic2 p hp).2 i j p rfl
  have aH : matrixAnalyticOn ℝ (fun p : ParameterFiberPair G d e => hodgeMatrix (X.pr p.2.1)) S := (analytic_linear_map_comp (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) hHolom).1
  have ay := (analytic_linear_map_comp Q hPrFirst).1
  have hy : ∀ γ : Γ, ∀ p ∈ S, Q (X.v (act5 γ.1 p.2.1)) = repMatrix ℝ (X.π γ) * Q (X.v p.2.1) := fun γ p hp => by
    rw [(X.law γ p hp).1, map_add, hQ, hQ, hQ, hStep16, p2 _ (real_matrix_mem_rational_span (hb γ)), sub_self, add_zero, Matrix.mul_sub]
  let φ : ParameterFiberPair G d e → ℝ := fun p => √(1 + hodgeTracePairing (hodgeMatrix (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)))
  have h0 : ∀ p ∈ S, 0 ≤ hodgeTracePairing (hodgeMatrix (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)) := fun p hp =>
    hodge_trace_pairing_eq_trace _ _ _ ▸ (trace_form_nonneg_definite (hpos p hp) _).1
  have key : ∀ (β : ℂ → ParameterFiberPair G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) →
      0 ≤ laplacian2 (fun t => φ (β t)) u ∧ (laplacian2 (fun t => φ (β t)) u = 0 → hNoPrimeFactor ℝ (fun t => Q (X.v (β t).2.1)) u 1 = 0) :=
    fun β u hβ hS => by
    have hu := hS.self_of_nhds
    refine sq _ _ _ _ _ _ u (analytic_comp_holomorphic aH hβ hu) (analytic_comp_holomorphic hHolom hβ hu) (analytic_comp_holomorphic ay hβ hu)
      (analytic_comp_holomorphic (analytic_linear_map_comp T hPrFirst).1 hβ hu) ?_
    filter_upwards [hS, hβ.eventually_analyticAt] with t ht hβ'
    refine ⟨hpos _ ht, fun w => ⟨?_, ?_⟩⟩
    · have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) t := AnalyticAt.comp (f := β) (pr_analyticAt X.toPeriodicAnalyticData ht) hβ'
      obtain ⟨h1, h2⟩ := deriv_comp_holomorphic (hCubic g).2.1 hτ (X.hAnalytic2 _ ht).2 w
      have h3 : imagPartMatrix (X.pr (β t).2.1) * imagPartMatrix (X.pr (β t).2.1) = -1 := (hFirstCond g _ (X.hAnalytic2 _ ht).2).2.1.1
      refine ((analytic_linear_map_comp (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) (analytic_comp_holomorphic hHolom hβ' ht)).2 t rfl w).trans ?_
      rw [h2, (hEstimate g _ (X.hAnalytic2 _ ht).2 _).1, ← h1, hodgeMatrix, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (imagPartMatrix _), h3,
        neg_one_mul, mul_neg]
      rfl
    · rw [(analytic_linear_map_comp Q (analytic_comp_holomorphic hPrFirst hβ' ht)).2 t rfl, (analytic_linear_map_comp T (analytic_comp_holomorphic hPrFirst hβ' ht)).2 t rfl,
        (deriv_I_direction_relations X hβ' ht w).1, hT _ ht]
  have hφ := hConnLift G d e h S Γ hc hconn.isPreconnected φ (fun p hp => by
      have h1 := ((u1 ℝ _ S).1 _ _ _ _ _ ((u1 ℝ _ S).1 _ _ _ (fun p : ParameterFiberPair G d e => (Q (X.v p.2.1))ᵀ) _
        (fun i j => ay j i) aH).1 ay).1
      have h2 := analyticAt_const (v := (1 : ℝ)).fun_add (analyticAt_linearFunctional_comp (traceLinearMap _ ℝ ℝ) fun i j => h1 i j p hp)
      exact ((h2.contDiffAt (n := ⊤)).sqrt (add_pos_of_pos_of_nonneg one_pos (h0 p hp)).ne').analyticAt)
    (fun γ hγ p hp => by
      have h1 : repMatrix ℝ (X.π ⟨γ, hγ⟩)⁻¹ * repMatrix ℝ (X.π ⟨γ, hγ⟩) = 1 := by rw [← cast_matrix_mul2, inv_mul_cancel, cast_matrix_one2]
      have h2 : (repMatrix ℝ (X.π ⟨γ, hγ⟩))ᵀ * hodgeMatrix (X.pr (act5 γ p.2.1)) * repMatrix ℝ (X.π ⟨γ, hγ⟩) = hodgeMatrix (X.pr p.2.1) := by
        rw [X.stab ⟨γ, hγ⟩ p hp, hodgeMatrix, hodgeMatrix, ((hCubic g).2.2 _).2 _ (X.hAnalytic2 p hp).2, conjAction3]
        conv_rhs => rw [← symplectic_transpose_mul_J_mul ℝ (X.π ⟨γ, hγ⟩)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      simp only [φ, actFiber]
      rw [hy ⟨γ, hγ⟩ p hp, ← h2]
      simp only [hodgeTracePairing, transpose_mul, Matrix.mul_assoc])
    (fun β u hβ hS => (key β u hβ hS).1) fun β hβ => by
      obtain ⟨C, hC⟩ := X.tagCoordMap β hβ
      refine sublinear_of_sq_le_mul (C := 1 + C) fun u hu => ?_
      have h1 := orthProj_le (hpos _ (hβ.mem u hu)) P (fun x => p2 _ (p1 x)) (hComponent13 _ (hβ.mem u hu)) (X.v (β u).2.1)
      rw [Real.sq_sqrt (add_nonneg zero_le_one (h0 _ (hβ.mem u hu))), hQ]
      linarith [(hC u hu).1, one_le_half_plane_factor hu]
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hcst : ∀ p ∈ S, Q (X.v p0.2.1) = Q (X.v p.2.1) := fun p hp => by
    ext i j
    exact hDist G d e h S Γ hc hconn.isPreconnected (fun p => Q (X.v p.2.1) i j) (ay i j) (fun β hβ hS =>
      congrFun (congrFun ((key β 0 hβ hS).2 (locally_const_imp_zero (hS.mono fun t ht => hφ _ ht p0 hp0))) i) j) p0 hp0 p hp
  refine ⟨Q (X.v p0.2.1), fun γ => (hy γ p0 hp0).symm.trans (hcst _ (hc.exists_stabilize_of_monotone γ.1 γ.2 p0 hp0)).symm, fun p hp => ?_⟩
  rw [hcst p hp, hQ, sub_sub_cancel]
  exact p1 _

theorem invariant_functional_bound_from_inputs : InvariantFunctionalBoundFromInputs := by
  intro hFirstCond hCubic2 exists_component_poly G g r d e _ _ h S Γ hc hconn X B _ χ hχ
  let K : Submodule ℚ (IsPowerProductForm g r ℚ) := Submodule.span ℚ {z | ∃ γ, ∃ x ∈ B, z = repMatrix ℚ (X.π γ) * x - x}
  have hK : ∀ γ, ∀ x ∈ B, repMatrix ℚ (X.π γ) * x - x ∈ K := fun γ x hx => Submodule.subset_span ⟨γ, x, hx, rfl⟩
  obtain ⟨P, p1, p2, hStep16, hComponent13⟩ := exists_component_poly G g r d e h S Γ hc hconn X K fun δ z hz => by
    refine Submodule.span_le (p := K.comap (mulLeftLinearMap _ ℚ (repMatrix ℚ (X.π δ)))) |>.2 ?_ hz
    rintro _ ⟨γ, x, hx, rfl⟩
    have := K.sub_mem (hK (δ * γ) x hx) (hK δ x hx)
    rw [sub_sub_sub_cancel_right, map_mul, cast_matrix_mul2, Matrix.mul_assoc, ← Matrix.mul_sub] at this
    exact this
  have h1 : ∀ z ∈ baseChangeSubmodule ℝ K, χ z = 0 := map_mem_of_span ⊥ χ fun z hz => by
    show χ (realMatrix z) = 0
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨γ, x, hx, rfl⟩ := hz
      rw [real_matrix_sub, real_matrix_cast_mul, map_sub, hχ γ _ (real_matrix_mem_rational_span hx), sub_self]
    | zero => rw [← sub_self 0, real_matrix_sub, sub_self, map_zero]
    | add x y _ _ hx hy => rw [real_matrix_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [cast_smul4, map_smul, hx, smul_zero]
  have h2 : ∀ γ, ∀ x ∈ baseChangeSubmodule ℝ B, repMatrix ℝ (X.π γ) * x - x ∈ baseChangeSubmodule ℝ K := fun γ =>
    map_mem_of_span _ (mulLeftLinearMap _ ℝ (repMatrix ℝ (X.π γ)) - LinearMap.id) fun x hx => by
      have := real_matrix_mem_rational_span (hK γ x hx)
      rwa [real_matrix_sub, real_matrix_cast_mul] at this
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hpos : ∀ p ∈ S, (hodgeMatrix (X.pr p.2.1)).PosDef := fun p hp => (hFirstCond g _ (X.hAnalytic2 p hp).2).2.1.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : IsPowerProductForm g r ℝ, ∀ z, χ z = (zᵀ * (hodgeMatrix (X.pr p0.2.1) * μ)).trace :=
    ⟨(hodgeMatrix (X.pr p0.2.1))⁻¹ * of fun i j => χ (single i j 1), fun z => by
      rw [mul_nonsing_inv_cancel_left _ _ (hpos p0 hp0).det_pos.ne'.isUnit, linearFunctional_eq_sum_entries χ z, Finset.sum_comm]
      rfl⟩
  refine ⟨(μᵀ * (hodgeMatrix (X.pr p0.2.1) * μ)).trace, fun p hp x hx => ?_⟩
  have h3 : ∀ γ, repMatrix ℝ (X.π γ) * (x - P x) = x - P x := fun γ => by
    have := p2 _ (h2 γ x hx)
    rw [map_sub, hStep16, sub_eq_sub_iff_sub_eq_sub, ← neg_inj, neg_sub, neg_sub] at this
    rw [Matrix.mul_sub, this]
  have h4 := trace_form_cauchy_schwarz (hpos p0 hp0) (x - P x) μ
  rw [← hμ, map_sub, h1 _ (p1 x), sub_zero, ← hodge_trace_pairing_eq_trace,
    pairing_eq_of_monodromy_span ((hCubic2 G d e h S Γ hc hconn g X.toPeriodicAnalyticData).1 p0 hp0 p hp) h3, mul_comm] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (orthProj_le (hpos p hp) P (fun x => p2 _ (p1 x)) (hComponent13 p hp) x)
    (trace_form_nonneg_definite (hpos p0 hp0) μ).1)

end MixedShimura2.AnalyticUniformization
