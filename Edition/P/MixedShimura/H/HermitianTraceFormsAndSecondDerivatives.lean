/- Reading edition
Proves local analyticity facts for matrix maps, derivative formulas for trace pairings and
square roots, and symmetry, positivity and Cauchy–Schwarz for positive definite trace
forms, assembling a Hermitian length estimate.
-/

import Mathlib
import P.MixedShimura.L.LiftGrowthAndSubharmonicConstancy
import P.Siegel.M.MatrixDerivativeFunctionals
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization

theorem analytic_eventually_nearby {m n : Type} [Fintype m] [Fintype n] {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrixAnalyticOn ℝ f {u}) :
    ∀ᶠ z in 𝓝 u, matrixAnalyticOn ℝ f {z} := by
  have : ∀ᶠ z in 𝓝 u, ∀ i j, AnalyticAt ℝ (fun x => f x i j) z :=
    eventually_all.2 fun i => eventually_all.2 fun j => (h i j u rfl).eventually_analyticAt
  filter_upwards [this] with z hz i j x hx
  exact hx ▸ hz i j

theorem analytic_add_and_deriv {m n : Type} {f f' : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrixAnalyticOn ℝ f {u}) (h' : matrixAnalyticOn ℝ f' {u}) :
    matrixAnalyticOn ℝ (fun z => f z + f' z) {u} ∧ ∀ w, hNoPrimeFactor ℝ (fun z => f z + f' z) u w = hNoPrimeFactor ℝ f u w + hNoPrimeFactor ℝ f' u w := by
  refine ⟨fun i j => (h i j).add (h' i j), fun w => ?_⟩
  ext i j
  simp only [hNoPrimeFactor, of_apply, Matrix.add_apply]
  rw [fderiv_fun_add (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl

theorem trace_pairing_analytic_deriv (u1 : hNeg) {p r : Type} [Fintype p] [Fintype r] {a b : ℂ → Matrix p r ℝ} {u : ℂ} (ha : matrixAnalyticOn ℝ a {u})
    (hb : matrixAnalyticOn ℝ b {u}) : AnalyticAt ℝ (fun z => ((a z)ᵀ * b z).trace) u ∧ ∀ w,
      fderiv ℝ (fun z => ((a z)ᵀ * b z).trace) u w = ((hNoPrimeFactor ℝ a u w)ᵀ * b u).trace + ((a u)ᵀ * hNoPrimeFactor ℝ b u w).trace := by
  obtain ⟨h1, h2⟩ := (u1 ℝ ℂ {u}).1 _ _ _ (fun z => (a z)ᵀ) b (fun i j => ha j i) hb
  refine ⟨analyticAt_linearFunctional_comp (traceLinearMap r ℝ ℝ) fun i j => h1 i j u rfl, fun w => ?_⟩
  refine (fderiv_linearFunctional_comp (traceLinearMap r ℝ ℝ) (fun i j => (h1 i j u rfl).differentiableAt) w).trans ?_
  rw [h2 u rfl, map_add]
  rfl

theorem mixed_second_deriv_cancel (u1 : hNeg) {m n : Type} {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrixAnalyticOn ℝ f {u}) :
    hNoPrimeFactor ℝ (fun z => hNoPrimeFactor ℝ f z (I * 1)) u 1 + hNoPrimeFactor ℝ (fun z => hNoPrimeFactor ℝ f z (I * I)) u I = 0 := by
  have h1 := fun v v' => ((u1 ℝ ℂ {u}).2.1 _ _ f h v).2 u rfl v'
  rw [h1 (I * I), mul_one, I_mul_I]
  ext i j
  simp [hNoPrimeFactor]

theorem second_deriv_sqrt_one_add {ψ : ℂ → ℝ} {u : ℂ} (hψ : AnalyticAt ℝ ψ u) (h0 : 0 ≤ ψ u) (w : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ (fun x => √(1 + ψ x)) z w) u w =
      (2 * (1 + ψ u) * fderiv ℝ (fun z => fderiv ℝ ψ z w) u w - fderiv ℝ ψ u w ^ 2) / (4 * √(1 + ψ u) ^ 3) := by
  have h1 : 0 < 1 + ψ u := by linarith
  have h2 : (fun z => fderiv ℝ (fun x => √(1 + ψ x)) z w) =ᶠ[𝓝 u] fun z => (2 * √(1 + ψ z))⁻¹ * fderiv ℝ ψ z w := by
    filter_upwards [hψ.eventually_analyticAt,
      (continuousAt_const.add hψ.continuousAt).eventually (lt_mem_nhds h1)] with z hz hz'
    rw [((hz.differentiableAt.hasFDerivAt.const_add 1).sqrt (ne_of_gt hz')).fderiv]
    simp
  have hs := Real.sqrt_pos.2 h1
  have h3 := (((Real.hasDerivAt_sqrt h1.ne').const_mul 2).fun_inv (by positivity)).comp_hasFDerivAt
    (f := fun z => 1 + ψ z) u (hψ.differentiableAt.hasFDerivAt.const_add 1)
  have h4 : DifferentiableAt ℝ (fun z => fderiv ℝ ψ z w) u :=
    hψ.fderiv.differentiableAt.clm_apply (differentiableAt_const w)
  rw [h2.fderiv_eq]
  refine (congrArg (fun L => L w) (h3.fun_mul h4.hasFDerivAt).fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp]
  have h5 := Real.sq_sqrt h1.le
  generalize √(1 + ψ u) = s at *
  rw [← h5]
  field_simp
  ring

theorem trace_form_symm {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : Mᵀ = M) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace = (bᵀ * (M * a)).trace := by
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

theorem trace_form_nonneg_definite {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a : Matrix p r ℝ) :
    0 ≤ (aᵀ * (M * a)).trace ∧ ((aᵀ * (M * a)).trace = 0 → a = 0) := by
  have h1 : ∀ j, 0 ≤ (aᵀ * (M * a)) j j := fun j => h.posSemidef.dotProduct_mulVec_nonneg (aᵀ j)
  refine ⟨Finset.sum_nonneg fun j _ => h1 j, fun h0 => ?_⟩
  ext i j
  by_contra hNonzero
  exact (h.dotProduct_mulVec_pos (x := aᵀ j) fun e => hNonzero (congrFun e i)).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 j).1 h0 j (Finset.mem_univ j))

theorem trace_form_cauchy_schwarz {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace ^ 2 ≤ (aᵀ * (M * a)).trace * (bᵀ * (M * b)).trace := by
  have := discrim_le_zero (a := (bᵀ * (M * b)).trace) (b := 2 * (aᵀ * (M * b)).trace) (c := (aᵀ * (M * a)).trace)
    fun t => by
      have h1 := (trace_form_nonneg_definite h (a + t • b)).1
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        trace_add, trace_smul, smul_eq_mul, trace_form_symm (M := M) h.1.eq b a] at h1
      linarith
  rw [discrim] at this
  linarith

theorem hermitian_length_from_inputs : HermitianLengthFromInputs := by
  intro u1 p r _ _ _ H K y q u0 hH hK hy hq hRelation
  simp only [Matrix.mul_assoc]
  set ψ : ℂ → ℝ := fun u => ((y u)ᵀ * (H u * y u)).trace with hψ
  have mul := fun u => (u1 ℝ ℂ {u}).1
  obtain ⟨hP, hD⟩ := hRelation.self_of_nhds
  have d1 : ∀ w, ∀ᶠ u in 𝓝 u0, fderiv ℝ ψ u w =
      ((y u)ᵀ * (hNoPrimeFactor ℝ q u (I * w) + hNoPrimeFactor ℝ q u (I * w) + H u * (hNoPrimeFactor ℝ K u (I * w) * y u))).trace := fun w => by
    filter_upwards [hRelation, analytic_eventually_nearby hH, analytic_eventually_nearby hy] with u h1 h2 h3
    obtain ⟨h4, h5⟩ := mul u _ _ _ H y h2 h3
    rw [(trace_pairing_analytic_deriv u1 h3 h4).2, h5 u rfl, trace_form_symm (M := H u) h1.1.1.eq, (h1.2 w).1, (h1.2 w).2]
    simp only [Matrix.mul_add, trace_add, Matrix.mul_assoc]
    ring
  have hsym : ∀ w, (H u0 * hNoPrimeFactor ℝ K u0 (I * w))ᵀ = H u0 * hNoPrimeFactor ℝ K u0 (I * w) := fun w => by
    rw [← (hD w).1]
    exact matrixDeriv_congr_eventually (f := fun z => (H z)ᵀ) (hRelation.mono fun z hz => hz.1.1.eq) w
  have d2 : ∀ w, ∃ n : ℝ, ((hNoPrimeFactor ℝ y u0 w)ᵀ * (H u0 * hNoPrimeFactor ℝ y u0 w)).trace ≤ n ∧ fderiv ℝ ψ u0 w ^ 2 ≤ 2 * ψ u0 * n ∧
      fderiv ℝ (fun z => fderiv ℝ ψ z w) u0 w = n + 2 * ((y u0)ᵀ * hNoPrimeFactor ℝ (fun z => hNoPrimeFactor ℝ q z (I * w)) u0 w).trace +
        ((y u0)ᵀ * (H u0 * (hNoPrimeFactor ℝ (fun z => hNoPrimeFactor ℝ K z (I * w)) u0 w * y u0))).trace := fun w => by
    have a1 := ((u1 ℝ ℂ {u0}).2.1 _ _ q hq (I * w)).1
    obtain ⟨a2, a3⟩ := mul u0 _ _ _ _ y ((u1 ℝ ℂ {u0}).2.1 _ _ K hK (I * w)).1 hy
    obtain ⟨hMulSpec, hMulEq⟩ := mul u0 _ _ _ H _ hH a2
    obtain ⟨hSquareSpec, a7⟩ := analytic_add_and_deriv a1 a1
    obtain ⟨hProductSpec, hProductEq⟩ := analytic_add_and_deriv hSquareSpec hMulSpec
    rw [Filter.EventuallyEq.fderiv_eq (d1 w), (trace_pairing_analytic_deriv u1 hy hProductSpec).2, hProductEq, a7, hMulEq u0 rfl, a3 u0 rfl, (d1 w).self_of_nhds,
      (hD w).1, ← (hD w).2]
    have s1 := trace_form_symm (r := r) (hsym w) (y u0)
    simp only [Matrix.mul_assoc] at s1
    generalize hNoPrimeFactor ℝ K u0 (I * w) = A, hNoPrimeFactor ℝ y u0 w = x at *
    have c1 := trace_form_cauchy_schwarz hP (y u0) x
    have c2 := trace_form_cauchy_schwarz hP (y u0) (x + A * y u0)
    refine ⟨(xᵀ * (H u0 * x)).trace + ((x + A * y u0)ᵀ * (H u0 * (x + A * y u0))).trace,
      le_add_of_nonneg_right (trace_form_nonneg_definite hP _).1, ?_, ?_⟩
    · rw [add_assoc, ← Matrix.mul_add (H u0), Matrix.mul_add (y u0)ᵀ, trace_add]
      nlinarith [sq_nonneg (((y u0)ᵀ * (H u0 * x)).trace - ((y u0)ᵀ * (H u0 * (x + A * y u0))).trace)]
    · have s2 := trace_form_symm (M := H u0) hP.1.eq (A * y u0) x
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc]
      linarith [s1 x, s1 (A * y u0)]
  obtain ⟨n1, hOneSpec, hOneEq, hOneBound⟩ := d2 1
  obtain ⟨nImag, hImagSpec, hImagEq, hImagBound⟩ := d2 I
  have e1 := congrArg (fun Z => ((y u0)ᵀ * Z).trace) (mixed_second_deriv_cancel u1 hq)
  have e2 := congrArg (fun Z => ((y u0)ᵀ * (H u0 * (Z * y u0))).trace) (mixed_second_deriv_cancel u1 hK)
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_zero, Matrix.zero_mul, trace_zero] at e1 e2
  have p0 : 0 ≤ ψ u0 := (trace_form_nonneg_definite hP _).1
  have hPsiAnalytic : AnalyticAt ℝ ψ u0 := (trace_pairing_analytic_deriv u1 hy (mul u0 _ _ _ H y hH hy).1).1
  have p1 := trace_form_nonneg_definite hP (hNoPrimeFactor ℝ y u0 1)
  have p2 := (trace_form_nonneg_definite hP (hNoPrimeFactor ℝ y u0 I)).1
  have hs : 0 < 4 * √(1 + ψ u0) ^ 3 := by positivity
  have key : 2 * (n1 + nImag) ≤ laplacian2 (fun u => √(1 + ψ u)) u0 * (4 * √(1 + ψ u0) ^ 3) := by
    have hSecondDerivImag : fderiv ℝ (fun z => fderiv ℝ ψ z I) u0 I = n1 + nImag - fderiv ℝ (fun z => fderiv ℝ ψ z 1) u0 1 := by
      linarith
    rw [laplacian2, second_deriv_sqrt_one_add hPsiAnalytic p0, second_deriv_sqrt_one_add hPsiAnalytic p0, ← add_div, div_mul_cancel₀ _ hs.ne', hSecondDerivImag]
    linarith
  refine ⟨nonneg_of_mul_nonneg_left (le_trans (by linarith [p1.1]) key) hs, fun h0 => p1.2 ?_⟩
  rw [h0, zero_mul] at key
  linarith [p1.1]

end MixedShimura2.AnalyticUniformization
