/- Reading edition
Bounds bounded-variation functions on [0,T], compares log(2+|t|) with a square root, and
proves the transform times a logarithmic derivative is integrable along vertical lines in
the strip.
-/

module

public import P.Zeta.L.LaplaceVerticalDecay
public import P.Zeta.L.LaplaceEntireness
public import P.Zeta.L.LogDerivativeZeroExpansion

@[expose] public section

namespace ZetaTheory.ExplicitFormula

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

private theorem bounded_on_Icc_of_bv {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) : ∃ M : ℝ, ∀ u ∈ Set.Icc 0 T, |F u| ≤ M := by
  refine ⟨|F 0| + (eVariationOn F (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have h1 := eVariationOn.edist_le F hu h0
  have h2 : dist (F u) (F 0) ≤ (eVariationOn F (Set.Icc 0 T)).toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hbv h1
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (F u) (F 0)
  linarith

private theorem log_two_add_le_four_sqrt (t : ℝ) : Real.log (2 + |t|) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have h1 := Real.log_le_rpow_div (x := 2 + |t|) (by positivity) (by norm_num : (0:ℝ) < 1 / 2)
  have h2 : (2 + |t|) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  have h3 : (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := by positivity
  have h5 : (2 + |t|) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (2 + |t|) ^ (1 / 2 : ℝ) := by ring
  rw [h5] at h1
  calc Real.log (2 + |t|) ≤ 2 * (2 + |t|) ^ (1 / 2 : ℝ) := h1
    _ ≤ 2 * ((2:ℝ) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 / 2 : ℝ)) := by linarith
    _ ≤ 2 * (2 * (1 + |t|) ^ (1 / 2 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right h3 h4]
    _ = 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by ring

theorem integrable_transform_mul_logDeriv (D : LogDerivDecomposition sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) (k : D.idx) {c : ℝ}
    (hc0 : 1 / 2 + δ ≤ c) (hc1 : c ≤ 2) :
    Integrable fun t : ℝ =>
      twistedCorrelationTransform T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I) := by
  set a : ℝ := c - (1 / 2 + δ) with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hALeTwo : a ≤ 2 := by rw [ha]; linarith
  have hz : ∀ t : ℝ, (c : ℂ) - (1 / 2 + δ) + t * I = (a : ℂ) + t * I := by
    intro t; rw [ha]; push_cast; ring
  have hIntervalEstimate := fun τ => laplace_decay_on_strip hT (hF τ).1 (hF τ).2.1 (-2) 2
  choose decayBound hDecayBound2 using hIntervalEstimate
  obtain ⟨logDerivConst, -, hL⟩ := D.exists_logDeriv_bound
  set S : ℝ := ∑ τ : G, decayBound (σ * τ) * decayBound τ with hS
  have hP : ∀ t : ℝ, ‖twistedCorrelationTransform T F σ (c - (1 / 2 + δ) + t * I)‖ ≤ S / (1 + |t|) ^ 2 := by
    intro t
    rw [hz t]
    unfold twistedCorrelationTransform
    rw [hS, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [norm_mul]
    have h1 := hDecayBound2 (σ * τ) a t (by linarith) hALeTwo
    have h2 := hDecayBound2 τ (-a) (-t) (by linarith) (by linarith)
    have hneg : -((a : ℂ) + t * I) = ((-a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [← hneg, abs_neg] at h2
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖truncatedLaplace T (F (σ * τ)) (a + t * I)‖ * ‖truncatedLaplace T (F τ) (-(a + t * I))‖
        ≤ decayBound (σ * τ) / (1 + |t|) * (decayBound τ / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = decayBound (σ * τ) * decayBound τ / (1 + |t|) ^ 2 := by field_simp
  have hLogDerivBound : ∀ t : ℝ, ‖logDeriv (D.fn k) (c + t * I)‖ ≤ logDerivConst * Real.log (2 + |t|) / δ := by
    intro t
    have hReEqC : ((c : ℂ) + t * I).re = c := by simp
    have hImEqT : ((c : ℂ) + t * I).im = t := by simp
    have := hL k δ (c + t * I) hδ (by linarith) (by rw [hReEqC]; exact hc0) (by rw [hReEqC]; linarith)
    rwa [hImEqT] at this
  have hLc : ∀ τ, Continuous (truncatedLaplace T (F τ)) := by
    intro τ
    obtain ⟨M, hM⟩ := bounded_on_Icc_of_bv hT.le (hF τ).2.1
    exact (laplace_differentiable hT.le (hF τ).1 hM).continuous
  have hShiftLineContinuous : Continuous (fun t : ℝ => (c : ℂ) - (1 / 2 + δ) + t * I) := by fun_prop
  have hPc : Continuous (fun t : ℝ => twistedCorrelationTransform T F σ (c - (1 / 2 + δ) + t * I)) := by
    unfold twistedCorrelationTransform
    exact continuous_finsetSum _ fun τ _ => ((hLc _).comp hShiftLineContinuous).mul ((hLc _).comp hShiftLineContinuous.neg)
  have hLogDerivMeasurable : Measurable (fun t : ℝ => logDeriv (D.fn k) (c + t * I)) := by
    have h1 : Measurable (logDeriv (D.fn k)) := by
      unfold logDeriv
      exact (measurable_deriv _).div (D.hDifferentiable k).continuous.measurable
    exact h1.comp (by fun_prop : Continuous (fun t : ℝ => (c : ℂ) + t * I)).measurable
  have hg : Integrable (fun t : ℝ => 4 * |S| * |logDerivConst| / δ * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hg.mono' (hPc.aestronglyMeasurable.mul hLogDerivMeasurable.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  have hx : 0 < 1 + |t| := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hxr : (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hx]
    norm_num
  have hS' : S / (1 + |t|) ^ 2 ≤ |S| / (1 + |t|) ^ 2 :=
    div_le_div_of_nonneg_right (le_abs_self S) (by positivity)
  have hLogTermLeSqrt : logDerivConst * Real.log (2 + |t|) / δ ≤ |logDerivConst| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / δ := by
    apply div_le_div_of_nonneg_right _ hδ.le
    calc logDerivConst * Real.log (2 + |t|) ≤ |logDerivConst| * Real.log (2 + |t|) :=
          mul_le_mul_of_nonneg_right (le_abs_self logDerivConst) hLogNonneg
      _ ≤ |logDerivConst| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (log_two_add_le_four_sqrt t) (abs_nonneg logDerivConst)
  rw [norm_mul, Real.norm_eq_abs t]
  calc ‖twistedCorrelationTransform T F σ (c - (1 / 2 + δ) + t * I)‖ * ‖logDeriv (D.fn k) (c + t * I)‖
      ≤ S / (1 + |t|) ^ 2 * (logDerivConst * Real.log (2 + |t|) / δ) :=
        mul_le_mul (hP t) (hLogDerivBound t) (norm_nonneg _) ((norm_nonneg _).trans (hP t))
    _ ≤ |S| / (1 + |t|) ^ 2 * (|logDerivConst| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / δ) :=
        mul_le_mul hS' hLogTermLeSqrt ((norm_nonneg _).trans (hLogDerivBound t)) (by positivity)
    _ = 4 * |S| * |logDerivConst| / δ * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) := by ring
    _ = 4 * |S| * |logDerivConst| / δ * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [hxr]

end ZetaTheory.ExplicitFormula
