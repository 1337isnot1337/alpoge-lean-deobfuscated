/- Reading edition
P.M10944 in project-zeros and project-zilber-pink

When does weak convergence also give convergence of ∫ f for unbounded f?

Lines 15–33 of the source turn pointwise convergence of characteristic functions into
convergence of ∫ g for every bounded continuous g. The rest extends this to a continuous f
that may be unbounded, when the second moments ∫ f² stay below one bound B.

Clip f at level R, replacing each value by the nearest point of [−R, R]. Nothing changes where
|f| ≤ R. Elsewhere the change is |f| − R, which is at most f²/R because |f| > R. Integrating,
clipping moves the mean by at most (∫ f²)/R, for any probability measure with f² integrable
(lines 39–64).

For the means (lines 66–87) let C be |B| + 1 plus the second moment of the limit, and R = 3C/ε.
Then clipping costs at most ε/3 under the limit and under every ν i. The uniform bound lets
one R serve all i. With R fixed, the clipped f is one bounded continuous
function, so its means eventually differ by less than ε/3. The three errors add up to less
than ε.

A bound on the second moments is a real restriction. Mass 1/N at the point N and the rest at 0
converges weakly to the point mass at 0, but every mean is 1. The second moments are N.
P.M45230 combines both halves in a Gaussian limit theorem.
-/

module
public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology BoundedContinuousFunction
noncomputable section
namespace AuxiliaryTheory.MomentConvergence

section FiniteDimensional2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : ℕ → Measure E} {weakLimit : Measure E}
  [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure weakLimit]

theorem tendsto_integral_of_charFunDual
    (h : ∀ L : StrongDual ℝ E, Tendsto (fun i => charFunDual (ν i) L) atTop (𝓝 (charFunDual weakLimit L)))
    (g : E →ᵇ ℝ) : Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂weakLimit)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E →L[ℝ] F := (toEuclidean : E ≃L[ℝ] F)
  have he : Measurable e := e.continuous.measurable
  have hp : ∀ ρ : Measure E, IsProbabilityMeasure ρ → IsProbabilityMeasure (ρ.map e) :=
    fun ρ _ => (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 ‹_›
  let μ : ℕ → ProbabilityMeasure F := fun i => ⟨(ν i).map e, hp _ inferInstance⟩
  have hμ : Tendsto μ atTop (𝓝 ⟨weakLimit.map e, hp _ inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simpa only [μ, ProbabilityMeasure.coe_mk, charFun_eq_charFunDual_toDualMap, charFunDual_map]
      using h _
  have key := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
    (g.compContinuous ⟨_, (toEuclidean : E ≃L[ℝ] F).symm.continuous⟩)
  simp only [μ, ProbabilityMeasure.coe_mk] at key
  rw [integral_map he.aemeasurable (by fun_prop), funext fun i => integral_map he.aemeasurable
    (by fun_prop)] at key
  simpa [e, BoundedContinuousFunction.compContinuous_apply] using key

end FiniteDimensional2

section MeasureEstimates

def cut2 (R a : ℝ) : ℝ := max (-R) (min R a)

theorem abs_clip_le {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |cut2 R a| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_sub_clip_le_sq_div {R : ℝ} (hR : 0 < R) (a : ℝ) : |a - cut2 R a| ≤ a ^ 2 / R := by
  rw [le_div_iff₀ hR]; unfold cut2
  rcases le_or_gt a R with h | h
  · rw [min_eq_right h]; rcases le_or_gt (-R) a with h' | h'
    · simp [max_eq_right h']; positivity
    · rw [max_eq_left h'.le, abs_of_neg (by linarith)]; nlinarith
  · rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_pos (by linarith)]; nlinarith

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ℝ}

def boundedClip (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) : E →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => cut2 R (f z)) (continuous_const.max (continuous_const.min hf)) R
    fun z => abs_clip_le hR (f z)

theorem integral_clip_error_le2 (hf : Continuous f) {R : ℝ} (hR : 0 < R) (ρ : Measure E)
    [IsProbabilityMeasure ρ] (h2 : MemLp f 2 ρ) :
    |∫ z, f z ∂ρ - ∫ z, boundedClip hf hR.le z ∂ρ| ≤ (∫ z, f z ^ 2 ∂ρ) / R := by
  have hi := h2.integrable one_le_two; have hc := (boundedClip hf hR.le).integrable ρ
  rw [← integral_sub hi hc, ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi.sub hc).abs
    (h2.integrable_sq.div_const R) fun z => abs_sub_clip_le_sq_div hR (f z))

theorem tendsto_integral_of_second_moment {ν : ℕ → Measure E} {weakLimit : Measure E}
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure weakLimit]
    (hw : ∀ g : E →ᵇ ℝ, Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂weakLimit)))
    (hf : Continuous f) (h2 : ∀ i, MemLp f 2 (ν i)) (hLimitMemLp : MemLp f 2 weakLimit) {B : ℝ}
    (hB : ∀ i, ∫ z, f z ^ 2 ∂ν i ≤ B) : Tendsto (fun i => ∫ z, f z ∂ν i) atTop (𝓝 (∫ z, f z
        ∂weakLimit)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set C := |B| + ∫ z, f z ^ 2 ∂weakLimit + 1
  have h0 : 0 ≤ ∫ z, f z ^ 2 ∂weakLimit := integral_nonneg fun z => sq_nonneg (f z)
  have hC : 0 < C := by linarith [abs_nonneg B]
  have hR : 0 < 3 * C / ε := by positivity
  have hCDivScaleEq : C / (3 * C / ε) = ε / 3 := by field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hw (boundedClip hf hR.le)) (ε / 3) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  have h1 := integral_clip_error_le2 hf hR (ν i) (h2 i)
  have h3 := integral_clip_error_le2 hf hR weakLimit hLimitMemLp
  have hIntegralSqDivScaleLe : (∫ z, f z ^ 2 ∂ν i) / (3 * C / ε) ≤ ε / 3 :=
    hCDivScaleEq ▸ div_le_div_of_nonneg_right (by linarith [hB i, le_abs_self B]) hR.le
  have hIntegralSqDivLe : (∫ z, f z ^ 2 ∂weakLimit) / (3 * C / ε) ≤ ε / 3 :=
    hCDivScaleEq ▸ div_le_div_of_nonneg_right (by linarith [abs_nonneg B]) hR.le
  rw [abs_le] at h1 h3; have h4 := hN i hi; rw [Real.dist_eq, abs_lt] at h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

end MeasureEstimates

end AuxiliaryTheory.MomentConvergence
