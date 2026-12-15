/- Reading edition
Uses continuous approximations of upper quadrants to identify measure limits and computes
the distribution, second moment, and positive part integrals of Gaussian differences.
-/

module

public import P.Auxiliary.J.JointMeasureMarginalsAndMoments
public import P.Auxiliary.B.BivariateMgfGaussianPairs
public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory

private theorem map_min_sub_Ici (μ : Measure (ℝ × ℝ)) (a b c : ℝ) :
    (μ.map fun z => min (z.1 - a) (z.2 - b)).real (Ici c) =
      μ.real (Ici (a + c) ×ˢ Ici (b + c)) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
  congr 1
  ext z
  simp only [mem_preimage, mem_Ici, le_min_iff, mem_prod, le_sub_iff_add_le']

private theorem le_quadrant_of_le_shrunk (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {t a b : ℝ}
    (h : ∀ ε > 0, t ≤ μ.real (Ici (a - ε) ×ˢ Ici (b - ε))) : t ≤ μ.real (Ici a ×ˢ Ici b) := by
  simpa [map_min_sub_Ici] using le_measure_ici_of_forall_lt (μ.map fun z => min (z.1 - a) (z.2 - b))
    (c := 0) fun c' hc' => by simpa [map_min_sub_Ici] using h (-c') (by linarith)

private theorem exists_continuous_quadrant_approx (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
    (∀ z, |f z| ≤ 1) ∧ ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ],
      μ.real (Ici a ×ˢ Ici b) ≤ ∫ z, f z ∂μ ∧
        ∫ z, f z ∂μ ≤ μ.real (Ici (a - ε) ×ˢ Ici (b - ε)) := by
  set g : ℝ → ℝ := fun x => max 0 (min 1 ((x + ε) / ε))
  have hGRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hGOne : ∀ x, 0 ≤ x → g x = 1 := fun x hx => by
    simp [g, min_eq_left ((one_le_div hε).2 (by linarith : ε ≤ x + ε))]
  have hGZero : ∀ x, x < -ε → g x = 0 := fun x hx =>
    max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
  have hf : ∀ z : ℝ × ℝ, 0 ≤ g (z.1 - a) * g (z.2 - b) ∧ g (z.1 - a) * g (z.2 - b) ≤ 1 :=
    fun z => ⟨mul_nonneg (hGRange _).1 (hGRange _).1, by nlinarith [hGRange (z.1 - a), hGRange (z.2 - b)]⟩
  have hs : ∀ u v : ℝ, MeasurableSet (Ici u ×ˢ Ici v) := fun u v =>
    measurableSet_Ici.prod measurableSet_Ici
  have hb : ∀ z : ℝ × ℝ, |g (z.1 - a) * g (z.2 - b)| ≤ 1 := fun z =>
    abs_le.2 ⟨by linarith [hf z], (hf z).2⟩
  refine ⟨fun z => g (z.1 - a) * g (z.2 - b), by fun_prop, hb, fun μ _ => ?_⟩
  have hi : Integrable (fun z : ℝ × ℝ => g (z.1 - a) * g (z.2 - b)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ hb)
  rw [← integral_indicator_one (hs a b), ← integral_indicator_one (hs _ _)]
  refine ⟨integral_mono ((integrable_const 1).indicator (hs a b)) hi
      (indicator_le' (fun z hz => ?_) fun z _ => (hf z).1),
    integral_mono hi ((integrable_const 1).indicator (hs _ _))
      (le_indicator (fun z _ => (hf z).2) fun z hz => ?_)⟩
  · simp [hGOne _ (sub_nonneg.2 hz.1), hGOne _ (sub_nonneg.2 hz.2)]
  · rcases not_and_or.1 hz with h | h
    · rw [hGZero (z.1 - a) (by linarith [not_le.1 h]), zero_mul]
    · rw [hGZero (z.2 - b) (by linarith [not_le.1 h]), mul_zero]

private theorem measure_eq_of_quadrant_eq {ν γ : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (h : ∀ a b, ν.real (Ici a ×ˢ Ici b) = γ.real (Ici a ×ˢ Ici b)) : ν = γ := by
  have hU : ⋃ n : ℕ, Ici (-(n : ℝ)) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨⌈-x⌉₊, show -(_ : ℝ) ≤ x from neg_le.2 (Nat.le_ceil _)⟩
  have hm : Monotone fun n : ℕ => Ici (-(n : ℝ)) := fun m n h => by
    simpa using h
  have hSpanning : IsCountablySpanning (range Ici : Set (Set ℝ)) := ⟨_, fun n => mem_range_self _, hU⟩
  have hgen := generateFrom_prod_eq hSpanning hSpanning
  rw [← borel_eq_generateFrom_Ici, ← BorelSpace.measurable_eq] at hgen
  refine Measure.ext_of_generateFrom_of_iUnion _
    (fun n : ℕ => Ici (-(n : ℝ)) ×ˢ Ici (-(n : ℝ))) hgen
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem (mem_range_self _)
      (mem_range_self _)) (fun n => measure_ne_top _ _) ?_
  · rw [iUnion_prod_of_monotone hm hm, hU, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem eq_of_quadrant_and_weak_limit {I : Type*} {l : Filter I} [l.NeBot]
    (μ : I → Measure (ℝ × ℝ))
    [∀ i, IsFiniteMeasure (μ i)] {ν γ : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hν : ∀ a b, Tendsto (fun i => (μ i).real (Ici a ×ˢ Ici b)) l (𝓝 (ν.real (Ici a ×ˢ Ici b))))
    (hγ : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ z, |f z| ≤ 1) →
      Tendsto (fun i => ∫ z, f z ∂μ i) l (𝓝 (∫ z, f z ∂γ))) : ν = γ := by
  refine measure_eq_of_quadrant_eq fun a b => le_antisymm (le_quadrant_of_le_shrunk γ fun ε hε => ?_)
    (le_quadrant_of_le_shrunk ν fun ε hε => ?_) <;> obtain ⟨f, hfCont, fb, hf⟩ := exists_continuous_quadrant_approx a b hε
  · exact (le_of_tendsto_of_tendsto' (hν a b) (hγ f hfCont fb) fun i => (hf (μ i)).1).trans (hf γ).2
  · exact (hf γ).1.trans
      (le_of_tendsto_of_tendsto' (hγ f hfCont fb) (hν (a - ε) (b - ε)) fun i => (hf (μ i)).2)

theorem integral_gaussianPair (p q r : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂gaussianPair p q r =
    ∫ z, f (p * z.1, q * z.1 + r * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
  integral_map (by fun_prop) hf.aestronglyMeasurable

theorem gaussianPair_quadrant (p q r a b : ℝ) :
    (gaussianPair p q r).real (Ici a ×ˢ Ici b) = gaussianQuadrant p q r a b := by
  rw [gaussianPair, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem map_gaussianPair_sub {p q r d : ℝ} (h : d ^ 2 = (p - q) ^ 2 + r ^ 2) :
    (gaussianPair p q r).map (fun z => z.1 - z.2) = (gaussianReal 0 1).map fun z => d * z := by
  have hLinComb : ∀ t : ℝ, ∀ z : ℝ × ℝ, t * (z.1 - z.2) = t * z.1 + -t * z.2 := fun t z => by ring
  refine map_eq_of_mgf_eq (by fun_prop) (by fun_prop) (fun t => ?_) (funext fun t => ?_)
  · simpa only [hLinComb] using gaussian_pair_has_all_exp_moments p q r t (-t)
  · have h₁ := bivariate_mgf_gaussian_pair p q r t (-t)
    simp only [bivariateMgf] at h₁
    simp only [mgf, hLinComb, h₁, ← mul_assoc, integral_exp_mul_standard_gaussian]
    congr 1
    linear_combination (-t ^ 2 / 2) * h

theorem integral_hinge_gaussianPair {p q r d : ℝ} (h : d ^ 2 = (p - q) ^ 2 + r ^ 2) (ϑ : ℝ) :
    ∫ z, max (z.1 - z.2 - ϑ) 0 ∂gaussianPair p q r = gaussianHinge d ϑ := by
  rw [← integral_map (f := fun w => max (w - ϑ) 0) (by fun_prop) (by fun_prop),
    map_gaussianPair_sub h, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem integral_sq_sub_gaussianPair (p q r : ℝ) :
    ∫ z, (z.1 - z.2) ^ 2 ∂gaussianPair p q r = (p - q) ^ 2 + r ^ 2 := by
  have hd := Real.sq_sqrt (show 0 ≤ (p - q) ^ 2 + r ^ 2 by positivity)
  have hSecondMoment : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using (variance_of_integral_eq_zero (X := id)
      aemeasurable_id (integral_id_gaussianReal (μ := 0) (v := 1))).symm
  rw [← integral_map (f := fun w => w ^ 2) (by fun_prop) (by fun_prop),
    map_gaussianPair_sub hd, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, hSecondMoment, mul_one, hd]

theorem map_pi_weighted_sum_insert {J : Type} [Fintype J] [DecidableEq J] (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ]
    (w : J → ℝ) {s : Finset J} {c : J} (hc : c ∉ s) :
    (Measure.pi fun _ : J => μ).map (fun ω => ∑ k ∈ insert c s, w k • ω k) =
      ((μ.map fun z => w c • z).prod
        ((Measure.pi fun _ : J => μ).map fun ω => ∑ k ∈ s, w k • ω k)).map fun p => p.1 + p.2 := by
  have hmeas : ∀ k, Measurable fun ω : J → ℝ × ℝ => w k • ω k := fun k => by fun_prop
  have h := ((iIndepFun_pi (μ := fun _ : J => μ) (X := fun k (z : ℝ × ℝ) => w k • z)
    fun k => by fun_prop).indepFun_finsetSum_of_notMem hmeas hc).symm
  simp only [Finset.sum_fn] at h
  have hMapEq : (Measure.pi fun _ : J => μ).map (fun ω => w c • ω c) = μ.map fun z => w c • z := by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : J => μ) c).map_eq]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  simp_rw [Finset.sum_insert hc]
  rw [← hMapEq]
  exact h.map_add_eq_map_conv_map₀ (hmeas c).aemeasurable
    (Finset.measurable_sum s fun k _ => hmeas k).aemeasurable

end AuxiliaryTheory
