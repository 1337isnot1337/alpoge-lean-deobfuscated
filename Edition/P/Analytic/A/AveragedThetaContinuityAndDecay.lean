/- Reading edition
Proves continuity of averaged weighted theta series for positive arguments and exponential
decay toward their constant terms using uniform Gaussian bounds.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions
import P.Analytic.T.ThetaTermDecayEstimates
import P.Analytic.L.LogarithmicPlaceCoordinates
import P.Analytic.U.UnitInvariantThetaSeries

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private lemma measurableSet_unit_domain (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (unitLatticeFundamentalDomain K) := by
  unfold unitLatticeFundamentalDomain
  exact ZSpan.fundamentalDomain_measurableSet _

open scoped Classical in
private lemma volume_unit_domain_lt_top (K : Type*) [Field K] [NumberField K] :
    volume (unitLatticeFundamentalDomain K) < ⊤ := by
  unfold unitLatticeFundamentalDomain
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma continuous_real_place_factor (A : Finset {v : InfinitePlace K // v.IsReal}) :
    Continuous fun y : logSpace K ↦ realPlaceExpFactor A y :=
  Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun v _ ↦ Real.continuous_exp.comp ((continuous_logPlaceCoord v.1).div_const 2))

private lemma continuous_scaled_gaussian (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K) :
    Continuous fun p : ℝ × logSpace K ↦ gaussianTerm2 A a (fun v ↦ p.1 * expLogPlaceCoord p.2 v) := by
  simp only [gaussianTerm2, expLogPlaceCoord]
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_const.mul
      (continuous_fst.mul (Real.continuous_exp.comp ((continuous_logPlaceCoord v).comp continuous_snd)))).mul
        continuous_const))).neg))

private lemma norm_real_place_factor_le (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |logPlaceCoord y v| ≤ R) :
    ‖realPlaceExpFactor A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [realPlaceExpFactor, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma norm_weighted_gaussian_le (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * gaussianTerm2 A a Y‖ ≤ B * ‖gaussianTerm2 A a (fun _ ↦ δ)‖ := by
  rw [norm_mul]
  exact mul_le_mul (hw a) (norm_thetaTerm_antitone A a _ _ hY) (norm_nonneg _)
    ((norm_nonneg _).trans (hw a))

private lemma summable_norm_weighted_gaussian (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable fun a : (S : Set K) ↦ ‖w a * gaussianTerm2 A (a : K) Y‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ norm_weighted_gaussian_le A w B hw a δ Y hY)
    ((summable_norm_gaussianTerm S hS A _ fun _ ↦ hδ).mul_left B)

private lemma norm_theta_le_gaussian_sum (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖thetaSeries2 (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖gaussianTerm2 A (a : K) (fun _ ↦ δ)‖ := by
  rw [thetaSeries_eq_tsum_thetaTerm, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (summable_norm_weighted_gaussian S hS w B hw A δ hδ Y hY)).trans
    (Summable.tsum_le_tsum (fun a ↦ norm_weighted_gaussian_le A w B hw a δ Y hY)
      (summable_norm_weighted_gaussian S hS w B hw A δ hδ Y hY)
      ((summable_norm_gaussianTerm S hS A _ fun _ ↦ hδ).mul_left B))

private lemma continuousOn_scaled_theta_integrand (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        realPlaceExpFactor A p.2 * thetaSeries2 (S : Set K) w A (fun v ↦ p.1 * expLogPlaceCoord p.2 v))
      {p | ∀ v, δ ≤ p.1 * expLogPlaceCoord p.2 v} := by
  refine ((continuous_real_place_factor A).comp continuous_snd).continuousOn.mul ?_
  simp_rw [thetaSeries_eq_tsum_thetaTerm]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖gaussianTerm2 A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul (continuous_scaled_gaussian A (a : K))).continuousOn)
    ((summable_norm_gaussianTerm S hS A _ fun _ ↦ hδ).mul_left B) ?_
  intro a p hp
  exact norm_weighted_gaussian_le A w B hw a δ _ hp

private lemma zero_term_empty_eq_weight (w : K → ℂ) (y : logSpace K)
    (Y : InfinitePlace K → ℝ) :
    realPlaceExpFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) y * (w 0 * gaussianTerm2 ∅ 0 Y) = w 0 := by
  simp [realPlaceExpFactor, gaussianTerm2]

private lemma zero_term_nonempty_eq_zero (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hA : A ≠ ∅) (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    realPlaceExpFactor A y * (w 0 * gaussianTerm2 A 0 Y) = 0 := by
  obtain ⟨v, hVMem⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h0 : (∏ v ∈ A, ((embedding_of_isReal v.2 (0 : K) : ℝ) : ℂ)) = 0 :=
    Finset.prod_eq_zero hVMem (by simp)
  simp [gaussianTerm2, h0, hA]

omit [NumberField K] in
private lemma summable_nonzero_ideal_elements (S : FractionalIdeal (𝓞 K)⁰ K) (g : K → ℝ)
    (hg : Summable fun a : (S : Set K) ↦ g a) :
    Summable fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦ g a :=
  hg.comp_injective (i := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K)))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma theta_sub_zero_eq_nonzero_sum (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ)
    (hsum : Summable fun a : (S : Set K) ↦ w a * gaussianTerm2 A (a : K) Y) :
    thetaSeries2 (S : Set K) w A Y - w 0 * gaussianTerm2 A 0 Y =
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, w a * gaussianTerm2 A (a : K) Y := by
  classical
  have h0 : (0 : K) ∈ (S : Set K) := S.zero_mem
  rw [thetaSeries_eq_tsum_thetaTerm, hsum.tsum_eq_add_tsum_ite ⟨0, h0⟩, add_sub_cancel_left]
  have hi : Function.Injective
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K))) :=
    fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [← hi.tsum_eq (f := fun n : (S : Set K) ↦
    if n = ⟨0, h0⟩ then 0 else w n * gaussianTerm2 A (n : K) Y)]
  · refine tsum_congr fun b ↦ ?_
    rw [if_neg]
    intro h
    exact b.2.2 (congrArg Subtype.val h)
  · intro a ha
    by_cases h : a = ⟨0, h0⟩
    · simp [Function.mem_support, h] at ha
    · exact ⟨⟨a.1, a.2, fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

open scoped Classical in
theorem continuousOn_averaged_theta (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (averagedThetaSeries (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := logPlaceCoord_bounded_on_domain (K := K)
  have hF := measurableSet_unit_domain K
  have : IsFiniteMeasure (volume.restrict (unitLatticeFundamentalDomain K)) :=
    isFiniteMeasure_restrict.mpr (volume_unit_domain_lt_top K).ne
  have hExpLower : ∀ y ∈ unitLatticeFundamentalDomain K, ∀ v, Real.exp (-R) ≤ expLogPlaceCoord y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  intro t₀ ht₀
  have hTZeroPos : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun t ↦ ∫ y in unitLatticeFundamentalDomain K,
    realPlaceExpFactor A y * thetaSeries2 (S : Set K) w A (fun v ↦ t * expLogPlaceCoord y v)) t₀
  set δ := t₀ / 2 * Real.exp (-R) with hDeltaDef
  have hδ : 0 < δ := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ unitLatticeFundamentalDomain K,
      (t, y) ∈ {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expLogPlaceCoord p.2 v} := by
    intro t ht y hy v
    exact mul_le_mul ht.le (hExpLower y hy v) (Real.exp_pos _).le (by linarith)
  have hcont := continuousOn_scaled_theta_integrand S hS w B hw A δ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
    (B * ∑' a : (S : Set K), ‖gaussianTerm2 A (a : K) (fun _ ↦ δ)‖))
  · filter_upwards [hnhds] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ hF
    have h2 : ContinuousOn (fun y : logSpace K ↦
        realPlaceExpFactor A y * thetaSeries2 (S : Set K) w A (fun v ↦ t * expLogPlaceCoord y v)) (unitLatticeFundamentalDomain K) := by
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (unitLatticeFundamentalDomain K)
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expLogPlaceCoord p.2 v} := fun y hy ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h2
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (norm_real_place_factor_le A R y (hR y hy))
      (norm_theta_le_gaussian_sum S hS w B hw A δ hδ _ (hmem t ht y hy)) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    have h1 : ContinuousOn (fun t : ℝ ↦
        realPlaceExpFactor A y * thetaSeries2 (S : Set K) w A (fun v ↦ t * expLogPlaceCoord y v)) (Set.Ioi (t₀ / 2)) := by
      have hg : Continuous fun t : ℝ ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_id.prodMk continuous_const
      have hmaps : Set.MapsTo (fun t : ℝ ↦ ((t, y) : ℝ × logSpace K)) (Set.Ioi (t₀ / 2))
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expLogPlaceCoord p.2 v} := fun t ht ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h1.continuousAt (Ioi_mem_nhds (by linarith))

open scoped Classical in
theorem averaged_theta_exp_decay (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := logPlaceCoord_bounded_on_domain (K := K)
  have hF := measurableSet_unit_domain K
  have hvol := volume_unit_domain_lt_top K
  have : IsFiniteMeasure (volume.restrict (unitLatticeFundamentalDomain K)) := isFiniteMeasure_restrict.mpr hvol.ne
  have hExpLower : ∀ y ∈ unitLatticeFundamentalDomain K, ∀ v, Real.exp (-R) ≤ expLogPlaceCoord y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨C, c, hc, hC⟩ := tsum_thetaTerm_exp_decay S hS A (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, realPlaceExpFactor A y * (w 0 * gaussianTerm2 A 0 Y) = k) ∧
      thetaConstantTerm K w A = ∫ _ in unitLatticeFundamentalDomain K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ zero_term_empty_eq_weight w y Y, ?_⟩
      rw [setIntegral_const, Complex.real_smul, Measure.real]
      simp [thetaConstantTerm, mul_comm]
    · refine ⟨0, fun y Y ↦ zero_term_nonempty_eq_zero w A hA y Y, ?_⟩
      simp [thetaConstantTerm, hA]
  refine ⟨Real.exp (R / 2) ^ A.card * (B * C) * volume.real (unitLatticeFundamentalDomain K), c, hc, fun t ht ↦ ?_⟩
  have hTPos14 : (0 : ℝ) < t := by linarith
  have hmem : ∀ y ∈ unitLatticeFundamentalDomain K, ∀ v, Real.exp (-R) ≤ t * expLogPlaceCoord y v := fun y hy v ↦ by
    have := hExpLower y hy v
    nlinarith [Real.exp_pos (-R)]
  have hint : Integrable (fun y : logSpace K ↦
      realPlaceExpFactor A y * thetaSeries2 (S : Set K) w A (fun v ↦ t * expLogPlaceCoord y v))
      (volume.restrict (unitLatticeFundamentalDomain K)) := by
    refine Integrable.of_bound ?_ (Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖gaussianTerm2 A (a : K) (fun _ ↦ Real.exp (-R))‖)) ?_
    · have hcont := continuousOn_scaled_theta_integrand S hS w B hw A (Real.exp (-R)) (Real.exp_pos _)
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (unitLatticeFundamentalDomain K)
          {p : ℝ × logSpace K | ∀ v, Real.exp (-R) ≤ p.1 * expLogPlaceCoord p.2 v} :=
        fun y hy ↦ hmem y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3.aestronglyMeasurable hF
    · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (norm_real_place_factor_le A R y (hR y hy))
        (norm_theta_le_gaussian_sum S hS w B hw A _ (Real.exp_pos _) _ (hmem y hy)) (norm_nonneg _)
        (by positivity)
  have hNormSubKBound : ∀ y ∈ unitLatticeFundamentalDomain K,
      ‖realPlaceExpFactor A y * thetaSeries2 (S : Set K) w A (fun v ↦ t * expLogPlaceCoord y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) := by
    intro y hy
    set Y : InfinitePlace K → ℝ := fun v ↦ t * expLogPlaceCoord y v with hYDef
    have hYPos : ∀ v, 0 < Y v := fun v ↦ mul_pos hTPos14 (Real.exp_pos _)
    have hsN := summable_norm_weighted_gaussian S hS w B hw A _ (Real.exp_pos _) Y (hmem y hy)
    rw [← hk y Y, ← mul_sub, theta_sub_zero_eq_nonzero_sum S w A Y hsN.of_norm, norm_mul]
    refine mul_le_mul (norm_real_place_factor_le A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hs1 := summable_nonzero_ideal_elements S (fun a ↦ ‖w a * gaussianTerm2 A a Y‖) hsN
    have hNormSumBound := summable_nonzero_ideal_elements S (fun a ↦ ‖gaussianTerm2 A a Y‖)
      (summable_norm_gaussianTerm S hS A Y hYPos)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum (g := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      B * ‖gaussianTerm2 A (a : K) Y‖) (fun a ↦ ?_) hs1 (hNormSumBound.mul_left B)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC (expLogPlaceCoord y) (hExpLower y hy) t ht) hB
  have heq : averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A = ∫ y in unitLatticeFundamentalDomain K,
      (realPlaceExpFactor A y * thetaSeries2 (S : Set K) w A (fun v ↦ t * expLogPlaceCoord y v) - k) := by
    rw [hk', integral_sub hint (integrable_const k)]
    rfl
  rw [heq]
  calc _ ≤ Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) *
        volume.real (unitLatticeFundamentalDomain K) := norm_setIntegral_le_of_norm_le_const hvol hNormSubKBound
    _ = _ := by ring

end HeckeAnalysis

end Deduction2
