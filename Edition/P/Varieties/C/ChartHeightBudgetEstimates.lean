/- Reading edition
Collects chart metric identities, continuity of summed metrics, tangent space
characterizations for points cut out by ideals, and an integral bound comparing pointwise
dominated functions against volume densities.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

noncomputable section

open Matrix Topology SmoothHypersurfaces2 Filter MeasureTheory MvPolynomial

namespace ProjectiveVarieties2.OperatorModel.nuProps

variable {n N r : ℕ}

theorem chartAt_pair (D : HolomorphicChartLaws) (Z : KahlerManifold n) (x : Z.M) : (∀ Ω : Z.M → ℂ, chartDensity Ω (chartAt (E n) x) (chartAt (E n) x x) = Ω x) ∧
    ∀ γ : Z.M → SquareMatrix n, chartMetric γ (chartAt (E n) x) (chartAt (E n) x x) = γ x := by
  have j : toMatrix5 (.id ℝ (E n)) = 1 := by
    ext i j
    simp [toMatrix5, Pi.single_apply, one_apply]
  simp [chartDensity, chartMetric, pull, ((D n Z).2.1 x).1, j]

theorem continuousAt_chartMetric_sum (L : BaseLaws2) {Z : KahlerManifold n} {γ : Fin r → Z.M → SquareMatrix n} {c : ComplexChart n Z.M} {y : E n} (h : ∀ i, ∃ θ, IsLocalKahlerPrimitive (chartMetric (γ i) c) θ y) :
    ContinuousAt (chartMetric (fun x => ∑ i, γ i x) c) y := by
  obtain ⟨m, ⟨G⟩⟩ := L.hOneLe11 n
  have : chartMetric (fun x => ∑ i, γ i x) c = fun y => ∑ i, chartMetric (γ i) c y := by
    ext1 y
    simp [chartMetric, pull, Finset.mul_sum, Finset.sum_mul]
  rw [this]
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨θ, h⟩ := h i
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 _ θ y h).self_of_nhds.1 j k).continuousAt

theorem exists_hasFDerivAt_eval_comp {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) (f : ComplexPolynomial N) :
    ∃ A, HasFDerivAt (𝕜 := ℂ) (fun z => eval (q z) f) A y ∧ ∀ w, A w = ∑ i, eval (q y) (pderiv i f) * fderiv ℂ q y w i := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simpa using hasFDerivAt_const a y, by simp⟩
  | add f g a b =>
    obtain ⟨A, a, a'⟩ := a
    obtain ⟨B, b, b'⟩ := b
    exact ⟨A + B, by simpa using a.fun_add b, fun w => by simp [a', b', add_mul, Finset.sum_add_distrib]⟩
  | mul_X f i a =>
    obtain ⟨A, a, a'⟩ := a
    refine ⟨_, by simpa only [map_mul, eval_X] using a.fun_mul (hasFDerivAt_pi'.1 h.hasFDerivAt i), fun w => ?_⟩
    simp [a', add_mul, Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply, apply_ite (eval (q y)), mul_assoc]

theorem fderiv_mem_tangent {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) {I : Ideal (ComplexPolynomial N)} {l : Fin N}
    (e : ∀ᶠ z in 𝓝 y, On2 I (RingHom.id ℂ) (q z) ∧ q z l = 1) (a : Fin n) : partialDeriv3 q y a ∈ ProjectiveVarieties2.tangent2 I (RingHom.id ℂ) (q y) ∧ partialDeriv3 q y a l = 0 := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨A, b, c⟩ := exists_hasFDerivAt_eval_comp h f
    have : A = 0 := b.unique ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.1.2 f hf))
    exact (c _).symm.trans (by rw [this]; rfl)
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 h.hasFDerivAt l).unique ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.2))) _

theorem exists_finrank_tangent {a b e : ℕ} {I : Ideal (ComplexPolynomial N)} {γ} (h : DeterminantChartData n a b e I γ) {x : E N} (hx : On2 I (RingHom.id ℂ) x) :
    ∃ T : Submodule ℂ (E N), Module.finrank ℂ T = n + 1 ∧ ∀ w, w ∈ T ↔ w ∈ ProjectiveVarieties2.tangent2 I (RingHom.id ℂ) x := by
  obtain ⟨w, c, p, q, -⟩ := h.2 ℂ (RingHom.id ℂ) x hx.1 hx.2
  exact ⟨_, (finrank_span_eq_card p).trans (Fintype.card_fin _), fun w => q ▸ Iff.rfl⟩

theorem int (L : ComplexLinearPullFacts) {Z : KahlerManifold n} {μ : Measure Z.M} (v : Z.IsVolumeMeasure μ) {f g : Z.M → ℝ} {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hFNonneg7 : ∀ x, 0 ≤ f x)
    (c : Continuous fun x => g x / (Z.g x).det.re) (h : ∀ x, f x ≤ b * s ^ 2 * g x) :
    ∫ x, f x / (Z.g x).det.re ∂μ ≤ (a + b * |∫ x, g x / (Z.g x).det.re ∂μ|) * s ^ 2 := by
  have := v.1
  have p := fun x => (((L n).2.1 _ (Z.pos x)).1).le
  calc _ ≤ ∫ x, b * s ^ 2 * (g x / (Z.g x).det.re) ∂μ := integral_mono_of_nonneg (.of_forall fun x => div_nonneg (hFNonneg7 x) (p x))
        ((c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
        (.of_forall fun x => (div_le_div_of_nonneg_right (h x) (p x)).trans_eq (mul_div_assoc _ _ _))
    _ ≤ b * s ^ 2 * |∫ x, g x / (Z.g x).det.re ∂μ| := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg ha (sq_nonneg s)]

end ProjectiveVarieties2.OperatorModel.nuProps
