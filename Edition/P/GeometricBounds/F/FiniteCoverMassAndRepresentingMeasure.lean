/- Reading edition
Bounds the mass of pullbacks by the covering degree times the base integral and constructs
a locally finite representing measure positive on nonempty open sets.
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.MeasureSpanProof
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

theorem measurable_fiber_tsum (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {g : X → ℝ≥0∞} (hg : Measurable (U.Ω.domRestrict g)) : Measurable fun ξ => ∑' x : U.stableLead ξ, g x := by
  obtain ⟨c, r, hcr⟩ := exists_countable_ball_cover_eq (isOpen_polynomial_nonzero U.Δ)
  set T : ComplexVec n → ℝ≥0∞ := fun ξ => ∑' x : U.stableLead ξ, g x with hT
  have hball : ∀ k, Measurable fun ξ : ball (c k) (r k) => T ξ := fun k => by
    obtain ⟨σ, hσ, hbij⟩ := (sh n X U hU).2.2.1 (ball (c k) (r k)) isOpen_ball (convex_ball _ _)
      fun ξ hξ => (hcr.subset (mem_iUnion_of_mem k hξ) :)
    have e : (fun ξ : ball (c k) (r k) => T ξ) =
        fun ξ : ball (c k) (r k) => ∑ i, U.Ω.domRestrict g ⟨σ i ξ, ((hσ i).2.2 ξ ξ.2).1⟩ :=
      funext fun ξ => tsum_eq_sum_of_bijOn (hbij ξ ξ.2) g
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      hg.comp ((continuousOn_iff_continuous_domRestrict.1 (hσ i).2.1).subtype_mk _).measurable
  have hTMeas : Measurable fun ξ : ↥{ξ : ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ := by
    have e : (fun ξ : ↥{ξ : ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ) = fun _ => 0 := funext fun ξ => by
      have : IsEmpty (U.stableLead ξ) := isEmpty_coe_sort.2 (fiber_eq_empty_of_discriminant_zero hU (not_not.1 ξ.2))
      exact tsum_empty
    rw [e]
    exact measurable_const
  intro u hu
  have hMeasInter : ∀ {s : Set (ComplexVec n)}, MeasurableSet s → Measurable (fun ξ : s => T ξ) → MeasurableSet (s ∩ T ⁻¹' u) :=
    fun hs h => by
      rw [← Subtype.image_preimage_coe]
      exact hs.subtype_image (h hu)
  rw [← univ_inter (T ⁻¹' u), ← union_compl_self {ξ : ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0},
    union_inter_distrib_right]
  refine .union ?_ (hMeasInter (isOpen_polynomial_nonzero U.Δ).measurableSet.compl hTMeas)
  rw [← hcr, iUnion_inter]
  exact .iUnion fun k => hMeasInter measurableSet_ball (hball k)

theorem mass_pull_le_degree_mul_lintegral (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) (u : ComplexVec n → ℝ≥0∞) :
    U.mass2 (fun x => u (U.p x)) ≤ U.indexWeight * ∫⁻ ξ, u ξ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · have : IsEmpty (U.stableLead ξ) := isEmpty_coe_sort.2 (fiber_eq_empty_of_discriminant_zero hU hξ)
    simp
  · obtain ⟨r, hr, σ, -, hσ, hbij⟩ := exists_ball_sections_bij_on_fibers sh hU hξ
    have hXiBall := mem_ball_self (x := ξ) hr
    simp [tsum_eq_sum_of_bijOn (hbij ξ hXiBall) fun x => u (U.p x), fun i => ((hσ i).2.2 ξ hXiBall).2]

omit [TopologicalSpace X] in
private theorem restrict_indicator_subtype_image (A : Set U.Ω) :
    U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞)) = A.indicator 1 :=
  funext fun _ => indicator_image Subtype.val_injective

omit [TopologicalSpace X] in
private theorem measure_eq_mass_indicator [MeasurableSpace U.Ω] {μ : Measure U.Ω}
    (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.mass2 g = ∫⁻ x, g x.1 ∂μ) {A : Set U.Ω}
    (hA : MeasurableSet A) : μ A = U.mass2 ((Subtype.val '' A).indicator 1) := by
  rw [hμ _ (restrict_indicator_subtype_image A ▸ measurable_one.indicator hA), ← lintegral_indicator_one hA,
    ← restrict_indicator_subtype_image A]
  rfl

theorem exists_measure_mass_eq_lintegral (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) [MeasurableSpace U.Ω] [BorelSpace U.Ω] :
    ∃ μ : Measure U.Ω, ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.mass2 g = ∫⁻ x, g x.1 ∂μ := by
  let κ : ComplexVec n → Measure U.Ω := fun ξ => Measure.sum fun x : U.stableLead ξ => Measure.dirac ⟨x.1, x.2.1⟩
  have hκ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → ∀ ξ, ∫⁻ x, g x.1 ∂κ ξ = ∑' x : U.stableLead ξ, g x :=
    fun g hg ξ => by
      rw [lintegral_sum_measure]
      exact tsum_congr fun x => lintegral_dirac' _ hg
  have hm : Measurable κ := Measure.measurable_of_measurable_coe _ fun A hA => by
    have hA' : Measurable (U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞))) :=
      restrict_indicator_subtype_image A ▸ measurable_one.indicator hA
    convert measurable_fiber_tsum sh hU hA' using 2 with ξ
    rw [← hκ _ hA', ← lintegral_indicator_one hA, ← restrict_indicator_subtype_image A]
    rfl
  refine ⟨Measure.bind volume κ, fun g hg => ?_⟩
  exact (lintegral_congr fun ξ => (hκ g hg ξ).symm).trans
    (Measure.lintegral_bind hm.aemeasurable hg.aemeasurable).symm

theorem locallyFiniteMeasure_of_mass_eq (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.mass2 g = ∫⁻ x, g x.1 ∂μ) :
    IsLocallyFiniteMeasure μ := by
  have hp : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.1 (sh n X U hU).1
  refine ⟨fun x => ⟨U.Ω.domRestrict U.p ⁻¹' ball (U.p x) 1,
    (isOpen_ball.preimage hp).mem_nhds (mem_ball_self one_pos), ?_⟩⟩
  have hu : Measurable ((ball (U.p x) 1).indicator (1 : ComplexVec n → ℝ≥0∞)) := measurable_one.indicator measurableSet_ball
  have key := mass_pull_le_degree_mul_lintegral sh hU ((ball (U.p x) 1).indicator 1)
  rw [hμ (fun y => (ball (U.p x) 1).indicator 1 (U.p y)) (hu.comp hp.measurable),
    lintegral_indicator_one measurableSet_ball] at key
  rw [← lintegral_indicator_one (hp.measurable measurableSet_ball)]
  exact lt_of_le_of_lt key (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)

theorem isOpenPosMeasure_of_mass_eq (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.mass2 g = ∫⁻ x, g x.1 ∂μ) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun W hW ⟨x, hx⟩ => ?_⟩
  obtain ⟨r, hr, σ, hσ, hSigmaLocal⟩ := exists_local_section_ball sh hU x.2
  have hnhds : σ ⁻¹' (Subtype.val '' W) ∈ 𝓝 (U.p x) := by
    rw [← mem_map, map_section_nhds_eq sh hU hσ (mem_ball_self hr), hSigmaLocal, ← map_nhds_subtype_val]
    exact image_mem_map (hW.mem_nhds hx)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hnhds (ball_mem_nhds _ hr))
  rw [measure_eq_mass_indicator hμ hW.measurableSet]
  refine ((measure_ball_pos volume (U.p x) hε).trans_le ?_).ne'
  rw [← lintegral_indicator_one measurableSet_ball]
  refine lintegral_mono fun ξ => indicator_apply_le' (fun hξ => ?_) fun _ => zero_le
  refine le_trans ?_ (ENNReal.le_tsum (⟨σ ξ, hσ.2.2 ξ (hsub hξ).2⟩ : U.stableLead ξ))
  exact (indicator_of_mem (show σ ξ ∈ Subtype.val '' W from (hsub hξ).1) (1 : X → ℝ≥0∞)).ge

end ArithmeticCore.MilnorWood2.ChartCover2.MeasureSpanProof
