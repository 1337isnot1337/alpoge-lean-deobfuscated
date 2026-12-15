/- Reading edition
Relates the squared norm of a chart-transformed form to the metric determinant, shows the
resulting density is chart-independent and continuous, and computes integrals against a
volume measure.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
set_option autoImplicit false

noncomputable section
open Filter Topology Complex MeasureTheory
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel.CanonicalVolumeDensity
variable {n : ℕ}

theorem norm_sq_chartDensity (C : ChartAnalysisLaws) {Z : KahlerManifold n} (Ω : Z.M → ℂ) {c : ComplexChart n Z.M} (hc : IsHolomorphicChart c) {x : Z.M} (hx : x ∈ c.source) :
    ‖chartDensity Ω c (c x)‖ ^ 2 = (toP c (c x)).det * ‖Ω x‖ ^ 2 := by
  have l1 := ((C.hGNonneg8 n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1).1
  rw [chartDensity, c.left_inv hx, norm_mul, mul_pow, l1]

theorem density_ratio_chart_invariant (C : ChartAnalysisLaws) {Z : KahlerManifold n} (Ω : Z.M → ℂ) {c : ComplexChart n Z.M} (hc : IsHolomorphicChart c) {x : Z.M} (hx : x ∈ c.source) :
    ‖chartDensity Ω c (c x)‖ ^ 2 / (chartMetric Z.g c (c x)).det.re = ‖Ω x‖ ^ 2 / (Z.g x).det.re := by
  obtain ⟨-, -, -, -, -, hLast⟩ := (C.hGNonneg8 n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1
  have pos : 0 < (toP c (c x)).det := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source hx)).2.2
  rw [norm_sq_chartDensity C Ω hc hx, chartMetric, c.left_inv hx, (hLast _).2.2.1, re_ofReal_mul, mul_div_mul_left _ _ pos.ne']

theorem continuous_density_ratio (C : ChartAnalysisLaws) {Z : KahlerManifold n} {Ω : Z.M → ℂ} (h : IsLocallyHolomorphic (n := n) Ω) :
    Continuous fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨c, hc, hx, hcProp⟩ := h x
  obtain ⟨m, ⟨G⟩⟩ := C.hOneLe11 n
  obtain ⟨p, s, -⟩ := (C.auxInput10 n _ G Z).2.2.1 c hc _ (c.map_source hx)
  have h1 : ContinuousAt (chartMetric Z.g c) (c x) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h0 : Continuous fun g : SquareMatrix n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h2 : ContinuousAt (fun y => ‖chartDensity Ω c y‖ ^ 2 / (chartMetric Z.g c y).det.re) (c x) :=
    (hcProp.self_of_nhds.continuousAt.norm.pow 2).div (h0.continuousAt.comp h1) ((C.hGNonneg8 n).2.1 _ p).1.ne'
  refine (ContinuousAt.comp (f := c) h2 (c.continuousAt hx)).congr ?_
  filter_upwards [c.open_source.mem_nhds hx] with u hu
  exact density_ratio_chart_invariant C Ω hc hu

theorem measurableSet_source_preimage {Z : KahlerManifold n} (c : ComplexChart n Z.M) {B : Set (E n)} (hB : MeasurableSet B) :
    MeasurableSet (c.source ∩ c ⁻¹' B) := by
  have h := c.open_source.measurableSet.subtype_image (c.continuousOn.domRestrict.measurable hB)
  convert h using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h1⟩, h2, rfl⟩
  · rintro ⟨y, h2, rfl⟩
    exact ⟨y.2, h2⟩

theorem image_source_preimage {Z : KahlerManifold n} (c : ComplexChart n Z.M) (B : Set (E n)) : c '' (c.source ∩ c ⁻¹' B) = c.target ∩ B := by
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨c.map_source h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨c.symm y, ⟨c.map_target h1, by rwa [Set.mem_preimage, c.right_inv h1]⟩, c.right_inv h1⟩

theorem integral_density (C : ChartAnalysisLaws) {Z : KahlerManifold n} {μ : Measure Z.M} (v : Z.IsVolumeMeasure μ) {Ω : Z.M → ℂ} (h : IsLocallyHolomorphic (n := n) Ω)
    {c : ComplexChart n Z.M} (hc : IsHolomorphicChart c) {B : Set (E n)} (hB : MeasurableSet B) {f : E n → ℂ}
    (hf : ∀ x ∈ c.source ∩ c ⁻¹' B, chartDensity Ω c (c x) = f (c x)) :
    ENNReal.ofReal (∫ x in c.source ∩ c ⁻¹' B, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂μ) ≤ ∫⁻ y in B, ‖f y‖ₑ ^ 2 := by
  have e := v.2.2 c ((C.D1 n Z).1 c hc).1 (fun x => ((‖Ω x‖ ^ 2 / (Z.g x).det.re : ℝ) : ℂ))
    (continuous_ofReal.comp (continuous_density_ratio C h)) _ Set.inter_subset_left (measurableSet_source_preimage c hB)
  rw [integral_complex_ofReal] at e
  have e0 : ∀ a : ℝ, ENNReal.ofReal a ≤ ‖(a : ℂ)‖ₑ := fun a => by
    rw [← ofReal_norm_eq_enorm, norm_real]
    exact ENNReal.ofReal_le_ofReal (le_abs_self a)
  refine (e0 _).trans ?_
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have m : MeasurableSet (c '' (c.source ∩ c ⁻¹' B)) := by
    rw [image_source_preimage]; exact c.open_target.measurableSet.inter hB
  refine (setLIntegral_congr_fun m (g := fun y => ‖f y‖ₑ ^ 2) ?_).le.trans
    (lintegral_mono_set (by rw [image_source_preimage]; exact Set.inter_subset_right))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p1, p2, -⟩ := (C.hGNonneg8 n).2.1 _ (Z.pos x)
  have e1 : (((toP c (c x)).det : ℝ) : ℂ) * (Z.g x).det * ((‖Ω x‖ ^ 2 / (Z.g x).det.re : ℝ) : ℂ) =
      ((‖f (c x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hf x hx, norm_sq_chartDensity C Ω hc hx.1]
    generalize (Z.g x).det.re = a at p1 p2
    rw [p2]
    norm_cast
    field_simp
  simp only [c.left_inv hx.1]
  rw [e1, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_real, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _)]

theorem all (C : ChartAnalysisLaws) {Z : KahlerManifold n} {μ : Measure Z.M} (v : Z.IsVolumeMeasure μ) {Ω : Z.M → ℂ} (h : IsLocallyHolomorphic (n := n) Ω)
    (A : ℕ → Set Z.M) (B : ℕ → Set (E n)) (f : ℕ → E n → ℂ) (hA : ∀ x, ∃ i, x ∈ A i)
    (H : ∀ i, MeasurableSet (B i) ∧ ((A i).Nonempty → ∃ c : ComplexChart n Z.M, IsHolomorphicChart c ∧
      A i = c.source ∩ c ⁻¹' B i ∧ ∀ x ∈ A i, chartDensity Ω c (c x) = f i (c x))) :
    ENNReal.ofReal (∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂μ) ≤ ∑' i, ∫⁻ y in B i, ‖f i y‖ₑ ^ 2 := by
  have := v.1
  have hi : Integrable (fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re) μ :=
    (continuous_density_ratio C h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : ∀ x, 0 ≤ ‖Ω x‖ ^ 2 / (Z.g x).det.re := fun x =>
    div_nonneg (sq_nonneg _) ((C.hGNonneg8 n).2.1 _ (Z.pos x)).1.le
  have u : (⋃ i, A i) = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hA x)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0), ← setLIntegral_univ, ← u]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun i => ?_)
  rcases (A i).eq_empty_or_nonempty with e | e
  · simp [e]
  · obtain ⟨c, hc, e1, e2⟩ := (H i).2 e
    rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall h0)]
    rw [e1] at e2 ⊢
    exact integral_density C v h hc (H i).1 e2

end ProjectiveVarieties2.OperatorModel.CanonicalVolumeDensity
