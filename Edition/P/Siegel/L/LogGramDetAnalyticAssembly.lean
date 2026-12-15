/- Reading edition
Combines analyticity of logarithms of positive polynomial evaluations, polynomial growth
bounds, and chain rules for matrix derivatives under linear maps to derive subharmonicity
and log-growth of log Gram determinants.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

section Calculus
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

private lemma analyticAt_mvEval_comp {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval (f y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hf i)

private lemma analyticAt_log_eval {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ)
    (hP : 0 < MvPolynomial.eval (f x) P) :
    AnalyticAt ℝ (fun y => Real.log (MvPolynomial.eval (f y) P)) x :=
  AnalyticAt.comp (f := fun y => MvPolynomial.eval (f y) P) (analyticAt_log hP)
    (analyticAt_mvEval_comp f x hf P)

private lemma exists_poly_growth_bound {σ : Type} (P : MvPolynomial σ ℝ) : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧
    ∀ (x : σ → ℝ) (X : ℝ), 1 ≤ X → (∀ e, |x e| ≤ X) → |MvPolynomial.eval x P| ≤ A * X ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x X _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨A, d, hA, h⟩ := hp
    obtain ⟨A', d', hA', h'⟩ := hq
    refine ⟨A + A', max d d', add_nonneg hA hA', fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((h x X hX hx).trans ?_) ((h' x X hX hx).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_left d d')) hA
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_right d d')) hA'
  | mul_X p i hp =>
    obtain ⟨A, d, hA, h⟩ := hp
    refine ⟨A, d + 1, hA, fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x X hX hx) (hx i) (abs_nonneg _)
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hX) d))

variable {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma linearMap_matrix_entry_expand (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (M : Matrix m n ℝ) (i : m')
    (j : n') : L M i j = ∑ k, ∑ l, M k l * L (single k l 1) i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  have hs : ∀ k l, single k l (M k l) = M k l • single k l (1 : ℝ) := fun k l => by
    ext a b
    by_cases h : k = a ∧ l = b <;> simp_all
  simp only [hs, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma analyticOn_linearMap_comp (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (s : Set E)
    (hF : matrixAnalyticOn ℝ F s) : matrixAnalyticOn ℝ (fun x => L (F x)) s := by
  intro i j x hx
  have he : (fun y => L (F y) i j) = ∑ k, ∑ l, fun y => F y k l * L (single k l 1) i j := by
    ext y
    simp [linearMap_matrix_entry_expand L (F y) i j, Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ fun k _ => Finset.analyticAt_sum _ fun l _ =>
    (hF k l x hx).mul analyticAt_const

private lemma matrixDeriv_linearMap_comp (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    hNoPrimeFactor ℝ (fun y => L (F y)) x v = L (hNoPrimeFactor ℝ F x v) := by
  ext i j
  have he : (fun y => L (F y) i j) = fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j :=
    funext fun y => linearMap_matrix_entry_expand L (F y) i j
  have hd : HasFDerivAt (fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j)
      (∑ k, ∑ l, L (single k l 1) i j • fderiv ℝ (fun y => F y k l) x) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => (hF k l).hasFDerivAt.mul_const _
  rw [linearMap_matrix_entry_expand L (hNoPrimeFactor ℝ F x v) i j]
  simp only [hNoPrimeFactor, of_apply, he, hd.fderiv, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma matrixDeriv_comp (F : E' → Matrix m n ℝ) (τ : E → E') (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) (τ x)) (hτ : DifferentiableAt ℝ τ x) :
    hNoPrimeFactor ℝ (fun y => F (τ y)) x v = hNoPrimeFactor ℝ F (τ x) (fderiv ℝ τ x v) := by
  ext i j
  have h := fderiv_comp x (hF i j) hτ
  simp only [hNoPrimeFactor, of_apply]
  exact congrArg (fun T => T v) h

end Calculus

theorem log_gram_det_from_inputs : LogGramDetFromInputs := by
  intro _ hChart hK1 g p r _ _ _ _ R B hB
  obtain ⟨hopen, hChartProp, -⟩ := hChart g
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ, Q = Matrix.det (Matrix.of fun a b : r =>
      ∑ k, ∑ l, MvPolynomial.C (B k a) * R.Hp k l * MvPolynomial.C (B l b)) := ⟨_, rfl⟩
  have hEvalQ : ∀ J : MatrixFamily g ℝ,
      MvPolynomial.eval (fun e => J e.1 e.2) Q = (Bᵀ * evalAtMatrix R.Hp J * B).det := by
    intro J
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Finset.sum_mul, evalAtMatrix]
    rw [Finset.sum_comm]
  have hpos : ∀ v ∈ heightSubmodule g, 0 < (Bᵀ * evalAtMatrix R.Hp (imagPartMatrix v) * B).det := fun v hWitness => by
    have h := (R.pos v hWitness).conjTranspose_mul_mul_same hB
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos
  have hAnalytic : ∀ v ∈ heightSubmodule g, ∀ i j, AnalyticAt ℝ (fun w => evalAtMatrix R.Hp (imagPartMatrix w) i j) v :=
    fun v hWitness i j => by
      simp only [evalAtMatrix, of_apply]
      have h := analyticAt_mvEval_comp (E := Point3 g) (fun w e => imagPartMatrix w e.1 e.2) v (fun e => hChartProp e.1 e.2 v hWitness)
        (R.Hp i j)
      exact h
  have key : ∀ (τ : ℂ → Point3 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ heightSubmodule g →
      0 ≤ laplacian2 (fun z => logGramDet (evalAtMatrix R.Hp (imagPartMatrix (τ z))) B) u ∧
      (laplacian2 (fun z => logGramDet (evalAtMatrix R.Hp (imagPartMatrix (τ z))) B) u = 0 →
        ∃ C : Matrix r r ℝ, R.rep2 (hNoPrimeFactor ℝ (fun z => imagPartMatrix (τ z)) u 1) * B = B * C) := by
    intro τ u hτ hu
    have hEventually : ∀ᶠ z in 𝓝 u, AnalyticAt ℂ τ z ∧ τ z ∈ heightSubmodule g :=
      hτ.eventually_analyticAt.and (hτ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu))
    have hAnalyticEntries : ∀ z, AnalyticAt ℂ τ z → τ z ∈ heightSubmodule g → ∀ i j,
        AnalyticAt ℝ (fun y => imagPartMatrix (τ y) i j) z := fun z hz hzs i j =>
      (hChartProp i j (τ z) hzs).comp (hz.restrictScalars (𝕜 := ℝ))
    have hAn : matrixAnalyticOn ℝ (fun z => imagPartMatrix (τ z)) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact hAnalyticEntries u hτ hu i j
    have hH : matrixAnalyticOn ℝ (fun z => evalAtMatrix R.Hp (imagPartMatrix (τ z))) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact (hAnalytic (τ u) hu i j).comp (hτ.restrictScalars (𝕜 := ℝ))
    have hrel : ∀ᶠ z in 𝓝 u, (evalAtMatrix R.Hp (imagPartMatrix (τ z))).PosDef ∧ ∀ w : ℂ,
        hNoPrimeFactor ℝ (fun y => evalAtMatrix R.Hp (imagPartMatrix (τ y))) z w =
          evalAtMatrix R.Hp (imagPartMatrix (τ z)) * hNoPrimeFactor ℝ (fun y => R.rep2 (imagPartMatrix (τ y))) z (I * w) := by
      filter_upwards [hEventually] with z ⟨hz, hzs⟩
      refine ⟨R.pos _ hzs, fun w => ?_⟩
      have hDiff : DifferentiableAt ℝ τ z := (hz.restrictScalars (𝕜 := ℝ)).differentiableAt
      have hI : fderiv ℝ τ z (I * w) = I • fderiv ℝ τ z w := by
        rw [(hz.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp only [ContinuousLinearMap.coe_restrictScalars']
        rw [← smul_eq_mul, map_smul]
      rw [matrixDeriv_comp (fun v => evalAtMatrix R.Hp (imagPartMatrix v)) τ z w
          (fun i j => (hAnalytic _ hzs i j).differentiableAt) hDiff, R.shiftDerivation _ hzs,
        matrixDeriv_linearMap_comp R.rep2 (fun y => imagPartMatrix (τ y)) z (I * w)
          (fun i j => (hAnalyticEntries z hz hzs i j).differentiableAt),
        matrixDeriv_comp imagPartMatrix τ z (I * w) (fun i j => (hChartProp i j _ hzs).differentiableAt) hDiff, hI]
    have hK : matrixAnalyticOn ℝ (fun z => R.rep2 (imagPartMatrix (τ z))) {u} := analyticOn_linearMap_comp R.rep2 _ _ hAn
    obtain ⟨h0, h1⟩ := hK1 p r _ _ B u hH hK hrel hB
    refine ⟨h0, fun hl => ?_⟩
    obtain ⟨C, hC⟩ := h1 hl
    refine ⟨C, ?_⟩
    rwa [matrixDeriv_linearMap_comp R.rep2 (fun y => imagPartMatrix (τ y)) u 1
      (fun i j => (hAnalyticEntries u hτ hu i j).differentiableAt)] at hC
  refine ⟨⟨fun v hWitness => ?_, fun τ u hτ hu => (key τ u hτ hu).1, ?_⟩,
    fun τ u hτ hu hl => (key τ u hτ hu).2 hl⟩
  ·
    have he : (fun w => logGramDet (evalAtMatrix R.Hp (imagPartMatrix w)) B) =
        fun w => Real.log (MvPolynomial.eval (fun e => imagPartMatrix w e.1 e.2) Q) :=
      funext fun w => by rw [hEvalQ]; rfl
    rw [he]
    have hp : 0 < MvPolynomial.eval (fun e => imagPartMatrix v e.1 e.2) Q := by
      rw [hEvalQ]
      exact hpos v hWitness
    have h := analyticAt_log_eval (E := Point3 g) (σ := hNLeMul3 g × hNLeMul3 g) (fun w e => imagPartMatrix w e.1 e.2) v
      (fun e => hChartProp e.1 e.2 v hWitness) Q
    exact h hp
  ·
    obtain ⟨A, d, hA, hBound⟩ := exists_poly_growth_bound Q
    have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log (A + 1) / Real.log 2 + d,
      add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hLogTwoPos.le) (Nat.cast_nonneg d),
      fun v hWitness X hX hXGe => ?_⟩
    have hXPos : 0 < X := by linarith
    have hb := hBound (fun e => imagPartMatrix v e.1 e.2) X (by linarith) (fun e => hXGe e.1 e.2)
    rw [hEvalQ] at hb
    have hLogLe : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hA1 : Real.log (A + 1) ≤ Real.log (A + 1) / Real.log 2 * Real.log X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLogTwoPos]
      exact mul_le_mul_of_nonneg_left hLogLe (Real.log_nonneg (by linarith))
    calc logGramDet (evalAtMatrix R.Hp (imagPartMatrix v)) B = Real.log (Bᵀ * evalAtMatrix R.Hp (imagPartMatrix v) * B).det := rfl
      _ ≤ Real.log ((A + 1) * X ^ d) := by
        refine Real.log_le_log (hpos v hWitness) ((le_abs_self _).trans (hb.trans ?_))
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hXPos.le d)
      _ = Real.log (A + 1) + d * Real.log X := by
        rw [Real.log_mul (by linarith) (pow_pos hXPos d).ne', Real.log_pow]
      _ ≤ (Real.log (A + 1) / Real.log 2 + d) * Real.log X := by
        rw [add_mul]
        linarith

end Siegel2.AnalyticUniformization
