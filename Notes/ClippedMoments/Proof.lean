import Mathlib

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace ClippedMoments

-- Project zeros · P.M10944 · lines 39–50 · adapted
-- The source has a² / R. Completing the square gives the extra factor 1/4.
noncomputable def clip (R a : ℝ) : ℝ := max (-R) (min R a)

theorem abs_clip_le {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |clip R a| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_error {R : ℝ} (hR : 0 < R) (a : ℝ) : |a - clip R a| ≤ a ^ 2 / (4 * R) := by
  rw [le_div_iff₀ (by positivity), clip]
  rcases le_total a R with below | above
  · rw [min_eq_right below]
    rcases le_total (-R) a with inside | low
    · rw [max_eq_right inside, sub_self, abs_zero, zero_mul]
      positivity
    · rw [max_eq_left low, abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg (a + 2 * R)]
  · rw [min_eq_left above, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg (a - 2 * R)]

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ℝ}

-- Project zeros · P.M10944 · lines 54–64 · adapted
noncomputable def clipped (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) : E →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => clip R (f z)) (continuous_const.max (continuous_const.min hf)) R
    fun z => abs_clip_le hR (f z)

/-- One measure: clipping at `R` moves the mean by at most the second moment over `4R`. -/
theorem mean_error (hf : Continuous f) {R : ℝ} (hR : 0 < R) (ρ : Measure E) [IsProbabilityMeasure ρ]
    (sq : MemLp f 2 ρ) :
    |∫ z, f z ∂ρ - ∫ z, clipped hf hR.le z ∂ρ| ≤ (∫ z, f z ^ 2 ∂ρ) / (4 * R) := by
  have hi := sq.integrable one_le_two
  have hc := (clipped hf hR.le).integrable ρ
  rw [← integral_sub hi hc, ← integral_div]
  exact abs_integral_le_integral_abs.trans (integral_mono (hi.sub hc).abs
    (sq.integrable_sq.div_const _) fun z => clip_error hR (f z))

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure E} {μ : Measure E}
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure μ]

/-- The second moment bound survives in the limit. Cap `f²` at `K`, pass to the
limit for this bounded function, and then let `K` grow. -/
theorem limit_moment [l.NeBot]
    (weak : ∀ g : E →ᵇ ℝ, Tendsto (fun i => ∫ z, g z ∂ν i) l (𝓝 (∫ z, g z ∂μ)))
    (hf : Continuous f) (sq : ∀ i, MemLp f 2 (ν i)) {B : ℝ} (bound : ∀ i, ∫ z, f z ^ 2 ∂ν i ≤ B) :
    MemLp f 2 μ ∧ ∫ z, f z ^ 2 ∂μ ≤ B := by
  have hB : 0 ≤ B := by
    obtain ⟨i⟩ := l.nonempty_of_neBot
    exact (integral_nonneg fun z => sq_nonneg (f z)).trans (bound i)
  have hf2 : Continuous fun z => f z ^ 2 := hf.pow 2
  have capped (K : ℕ) : ∫⁻ z, ENNReal.ofReal (min (f z ^ 2) K) ∂μ ≤ ENNReal.ofReal B := by
    have inRange (z : E) : 0 ≤ min (f z ^ 2) (K : ℝ) := le_min (sq_nonneg _) K.cast_nonneg
    let g : E →ᵇ ℝ := ofNormedAddCommGroup (fun z => min (f z ^ 2) (K : ℝ))
      (hf2.min continuous_const) K fun z => by
        rw [Real.norm_of_nonneg (inRange z)]
        exact min_le_right _ _
    have le : ∫ z, g z ∂μ ≤ B := le_of_tendsto (weak g) (.of_forall fun i =>
      (integral_mono (g.integrable _) (sq i).integrable_sq fun z => min_le_left _ _).trans (bound i))
    change ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (g.integrable μ) (.of_forall inRange)]
    exact ENNReal.ofReal_le_ofReal le
  have all : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ ≤ ENNReal.ofReal B := by
    have lim (z : E) : Tendsto (fun K : ℕ => ENNReal.ofReal (min (f z ^ 2) K)) atTop
        (𝓝 (ENNReal.ofReal (f z ^ 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (f z ^ 2)] with K hK
      rw [min_eq_left hK]
    calc _ = ∫⁻ z, liminf (fun K : ℕ => ENNReal.ofReal (min (f z ^ 2) K)) atTop ∂μ := by
          simp only [(lim _).liminf_eq]
      _ ≤ liminf (fun K : ℕ => ∫⁻ z, ENNReal.ofReal (min (f z ^ 2) K) ∂μ) atTop :=
          lintegral_liminf_le fun K => (hf2.min continuous_const).measurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop := liminf_le_liminf (.of_forall capped)
      _ = _ := liminf_const _
  have int : Integrable (fun z => f z ^ 2) μ :=
    ⟨hf2.measurable.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => sq_nonneg (f z))]
      exact all.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).2 int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun z => sq_nonneg (f z))] at all
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 all

-- Project zeros · P.M10944 · lines 66–87 · adapted
/-- Two clipping errors, each at most `B / (4R)`, and one bounded average. -/
theorem three_terms (hf : Continuous f) {R B : ℝ} (hR : 0 < R) (ρ σ : Measure E)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] (hρ : MemLp f 2 ρ) (hσ : MemLp f 2 σ)
    (bρ : ∫ z, f z ^ 2 ∂ρ ≤ B) (bσ : ∫ z, f z ^ 2 ∂σ ≤ B) :
    |∫ z, f z ∂ρ - ∫ z, f z ∂σ| ≤
      |∫ z, clipped hf hR.le z ∂ρ - ∫ z, clipped hf hR.le z ∂σ| + B / (2 * R) := by
  have eρ := (mean_error hf hR ρ hρ).trans (div_le_div_of_nonneg_right bρ (by positivity))
  have eσ := (mean_error hf hR σ hσ).trans (div_le_div_of_nonneg_right bσ (by positivity))
  have double : B / (2 * R) = B / (4 * R) + B / (4 * R) := by field_simp; ring
  rw [double]
  rw [abs_le] at eρ eσ
  have mid := abs_le.1 (le_refl |∫ z, clipped hf hR.le z ∂ρ - ∫ z, clipped hf hR.le z ∂σ|)
  rw [abs_le]
  constructor <;> linarith [eρ.1, eρ.2, eσ.1, eσ.2, mid.1, mid.2]

theorem means_converge
    (weak : ∀ g : E →ᵇ ℝ, Tendsto (fun i => ∫ z, g z ∂ν i) l (𝓝 (∫ z, g z ∂μ)))
    (hf : Continuous f) (sq : ∀ i, MemLp f 2 (ν i)) {B : ℝ} (bound : ∀ i, ∫ z, f z ^ 2 ∂ν i ≤ B) :
    Tendsto (fun i => ∫ z, f z ∂ν i) l (𝓝 (∫ z, f z ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨limSq, limBound⟩ := limit_moment weak hf sq bound
  have hB : 0 ≤ B := (integral_nonneg fun z => sq_nonneg (f z)).trans limBound
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- Fix the clipping level first. Only then let i vary.
  have hR : 0 < (B + 1) / ε := by positivity
  have small : B / (2 * ((B + 1) / ε)) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    field_simp
    linarith
  filter_upwards [Metric.tendsto_nhds.1 (weak (clipped hf hR.le)) (ε / 2) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  linarith [three_terms hf hR (ν i) μ (sq i) limSq (bound i) limBound]

end ClippedMoments
