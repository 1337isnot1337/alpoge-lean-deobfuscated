/- Reading edition
Uses continuous radial cutoffs and measurable fiber sums to deduce finite global mass from
finitely many Jacobian-weighted chart integrals.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec)

variable {X : Type} {n : ℕ}

private theorem is_covering_map_on_id [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := by
  intro x _
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun y => (⟨y.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

private theorem is_affine_pair_cover_id_one5 [TopologicalSpace X] (U : BranchedDomain X n) : U.IsCoveringOfDegree id 1 :=
  ⟨is_covering_map_on_id _, fun x _ => by simp⟩

private def radialCutoff2 (c : ComplexVec n) (r : ℝ) (ξ : ComplexVec n) : ℝ := min 1 (max 0 (3 - 2 * dist ξ c / r))

private theorem continuous_radial_cutoff (c : ComplexVec n) (r : ℝ) : Continuous (radialCutoff2 c r) := by
  unfold radialCutoff2; fun_prop

private theorem radial_cutoff_nonneg (c : ComplexVec n) (r : ℝ) (ξ : ComplexVec n) : 0 ≤ radialCutoff2 c r ξ :=
  le_min zero_le_one (le_max_left _ _)

private theorem radial_cutoff_le_one (c : ComplexVec n) (r : ℝ) (ξ : ComplexVec n) : radialCutoff2 c r ξ ≤ 1 := min_le_left _ _

private theorem radial_cutoff_eq_one_of_dist_le {c ξ : ComplexVec n} {r : ℝ} (hr : 0 < r) (h : dist ξ c ≤ r) : radialCutoff2 c r ξ = 1 := by
  have : 2 * dist ξ c / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem radial_cutoff_eq_zero_of_dist_ge {c ξ : ComplexVec n} {r : ℝ} (hr : 0 < r) (h : 3 / 2 * r ≤ dist ξ c) :
    radialCutoff2 c r ξ = 0 := by
  have : 3 ≤ 2 * dist ξ c / r := by rw [le_div_iff₀ hr]; linarith
  unfold radialCutoff2
  rw [max_eq_left (by linarith)]
  exact min_eq_right zero_le_one

open Classical in
private def LocalChart3.sectionCutoff (T : LocalChart3 X n) (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  if x ∈ T.V.Ω ∧ T.ι (T.V.p x) = x then ENNReal.ofReal (radialCutoff2 T.c T.r (T.V.p x) * F x) else 0

variable [TopologicalSpace X]

private theorem LocalChart3.continuous_on_section_cutoff (hAddition3 : BranchedDomainBasicProperties) (hFacts3 : MeasureAndSpanFacts) {U : BranchedDomain X n}
    {T : LocalChart3 X n} (hT : T.Adapted2 U) {F : X → ℝ} (hF : ContinuousOn F T.V.Ω) :
    ContinuousOn (T.sectionCutoff F) T.V.Ω := by
  have hPart := hT.1
  have hr : 0 < T.r := hT.2.1
  have hFiberProp := hT.2.2
  have hChangeVars := hAddition3 n X T.V hPart.1
  have hpc : ContinuousOn T.V.p T.V.Ω := hChangeVars.1
  have hloc := hChangeVars.2.2.2.1
  have : T2Space T.V.Ω := (hFacts3 n X T.V hPart.1).1.1
  intro x hx
  have hpx : ContinuousWithinAt T.V.p T.V.Ω x := hpc x hx
  by_cases hb : T.V.p x ∈ ball T.c (2 * T.r)
  · have hdom : T.V.p x ∈ T.regularLocus := ⟨hb, hPart.1.2.1 x hx⟩
    by_cases hι : T.ι (T.V.p x) = x
    · have hEventually67 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.ι (T.V.p y) = y := by
        have := hloc T.regularLocus T.ι hFiberProp (T.V.p x) hdom
        rwa [hι] at this
      have hcont : ContinuousWithinAt (fun y => ENNReal.ofReal (radialCutoff2 T.c T.r (T.V.p y) * F y)) T.V.Ω x :=
        ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (((continuous_radial_cutoff T.c T.r).continuousAt.comp_continuousWithinAt hpx).mul (hF x hx))
      refine hcont.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hEventually67, self_mem_nhdsWithin] with y hy hyImage
        simp [LocalChart3.sectionCutoff, hy, hyImage]
      · simp [LocalChart3.sectionCutoff, hι, hx]
    · have hx' : T.ι (T.V.p x) ∈ T.V.Ω := (hFiberProp.2.2 _ hdom).1
      have hdisj : Disjoint (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        have hNonzero : (⟨x, hx⟩ : T.V.Ω) ≠ ⟨T.ι (T.V.p x), hx'⟩ := fun h => hι (congrArg Subtype.val h).symm
        have := (Filter.disjoint_map Subtype.val_injective).2 (disjoint_nhds_nhds.2 hNonzero)
        rwa [map_nhds_subtype_val, map_nhds_subtype_val] at this
      have hDomainNhds : T.regularLocus ∈ 𝓝 (T.V.p x) := hFiberProp.1.mem_nhds hdom
      have htend : Tendsto (fun y => T.ι (T.V.p y)) (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((hFiberProp.2.1.continuousAt hDomainNhds).tendsto).comp hpx
        · filter_upwards [hpx hDomainNhds] with y hy
          exact (hFiberProp.2.2 _ hy).1
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hdisj
      have hEventually67 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.sectionCutoff F y = 0 := by
        filter_upwards [hA, htend hB] with y hyA hYB2
        have hNonzero : T.ι (T.V.p y) ≠ y := fun h => hAB.ne_of_mem hyA hYB2 h.symm
        simp [LocalChart3.sectionCutoff, hNonzero]
      have h0 : T.sectionCutoff F x = 0 := by simp [LocalChart3.sectionCutoff, hι]
      exact continuousWithinAt_const.congr_of_eventuallyEq hEventually67 h0
  · have hopen : IsOpen {ξ : ComplexVec n | 3 / 2 * T.r < dist ξ T.c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hmem : T.V.p x ∈ {ξ : ComplexVec n | 3 / 2 * T.r < dist ξ T.c} := by
      simp only [mem_ball, not_lt] at hb
      show 3 / 2 * T.r < dist (T.V.p x) T.c
      linarith
    have hEventually67 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.sectionCutoff F y = 0 := by
      filter_upwards [hpx (hopen.mem_nhds hmem)] with y hy
      simp [LocalChart3.sectionCutoff, radial_cutoff_eq_zero_of_dist_ge hr (le_of_lt hy)]
    have h0 : T.sectionCutoff F x = 0 := by simp [LocalChart3.sectionCutoff, radial_cutoff_eq_zero_of_dist_ge hr (le_of_lt hmem)]
    exact continuousWithinAt_const.congr_of_eventuallyEq hEventually67 h0

omit [TopologicalSpace X] in
private theorem LocalChart3.section_cutoff_mass_le_integral {T : LocalChart3 X n}
    (hΔ : ∀ x ∈ T.V.Ω, MvPolynomial.eval (T.V.p x) T.V.Δ ≠ 0) (hr : 0 < T.r) (F : X → ℝ) :
    T.V.mass2 (T.sectionCutoff F) ≤ ∫⁻ ζ in T.regularLocus, ENNReal.ofReal (F (T.ι ζ)) := by
  refine le_trans (lintegral_mono fun ξ => ?_) (lintegral_indicator_le _ _)
  have key : ∀ x : T.V.stableLead ξ, T.sectionCutoff F x ≠ 0 →
      T.ι ξ = x.1 ∧ T.sectionCutoff F x ≤ T.regularLocus.indicator (fun ζ => ENNReal.ofReal (F (T.ι ζ))) ξ := by
    intro x hx
    have hXInOmega : x.1 ∈ T.V.Ω := x.2.1
    have hpx : T.V.p x.1 = ξ := x.2.2
    unfold LocalChart3.sectionCutoff at hx ⊢
    split_ifs at hx ⊢ with hc
    · rw [hpx] at hc hx ⊢
      have hRadiusNeZero : radialCutoff2 T.c T.r ξ ≠ 0 := fun h => hx (by rw [h, zero_mul, ENNReal.ofReal_zero])
      have hlt : dist ξ T.c < 3 / 2 * T.r := by
        by_contra h
        exact hRadiusNeZero (radial_cutoff_eq_zero_of_dist_ge hr (not_lt.1 h))
      have hdom : ξ ∈ T.regularLocus := ⟨mem_ball.2 (by linarith), hpx ▸ hΔ x.1 hXInOmega⟩
      refine ⟨hc.2, ?_⟩
      rw [indicator_of_mem hdom, hc.2, ENNReal.ofReal_mul (radial_cutoff_nonneg _ _ _)]
      exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 (radial_cutoff_le_one _ _ _))
    · exact absurd rfl hx
  by_cases h : ∃ x : T.V.stableLead ξ, T.sectionCutoff F x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    rw [tsum_eq_single x₀ fun x hx => by
      by_contra h'
      exact hx (Subtype.ext ((key x h').1.symm.trans (key x₀ hx₀).1))]
    exact (key x₀ hx₀).2
  · push Not at h
    simp [h]

private theorem LocalChart3.section_cutoff_mass_lt_top (additionLawsExistIff : BoxEstimates) {U : BranchedDomain X n} {T : LocalChart3 X n} (hU : U.IsConnectedFiniteCover)
    (hT : T.Adapted2 U) {G : X → ℝ} (hG : ContinuousOn G U.Ω)
    (hfin : ∫⁻ ζ in T.regularLocus, ENNReal.ofReal (G (T.ι ζ) / ‖T.J (T.ι ζ)‖ ^ 2) < ⊤) :
    U.mass2 (T.sectionCutoff G) < ⊤ := by
  have hPart := hT.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, hEq97, -⟩ := hPart.2.2.1
    rw [hEq97]
    exact fun x hx => hx.1
  have hJacNeZero : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := hPart.2.2.2.2.2.1
  have hJacCont : ContinuousOn T.J T.V.Ω := (additionLawsExistIff.hAddition3 n X T.V hPart.1).2.2.2.2.2.1 T.J hPart.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => G x / ‖T.J x‖ ^ 2) T.V.Ω :=
    (hG.mono hVU).div (hJacCont.norm.pow 2) fun x hx => pow_ne_zero _ (norm_ne_zero_iff.2 (hJacNeZero x hx))
  have hcont := T.continuous_on_section_cutoff additionLawsExistIff.hAddition3 additionLawsExistIff.mass hT hF
  have key := ((additionLawsExistIff.change n X U T.V T.J hU hPart).2.2.2 X id 1 (is_affine_pair_cover_id_one5 U)).2.2.2.1 _ hcont
  have heq : (fun x => ‖T.J (id x)‖ₑ ^ 2 * T.sectionCutoff (fun x => G x / ‖T.J x‖ ^ 2) x) = T.sectionCutoff G := by
    funext x
    unfold LocalChart3.sectionCutoff
    split_ifs with h
    · have hNormBound := hJacNeZero x h.1
      rw [id, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · exact mul_zero _
  calc U.mass2 (T.sectionCutoff G) = (U.pull id).mass2 _ := by rw [← heq]; rfl
    _ = T.V.mass2 (T.sectionCutoff fun x => G x / ‖T.J x‖ ^ 2)    := key.symm
    _ ≤ _ := T.section_cutoff_mass_le_integral (fun x hx => hPart.1.2.1 x           hx) hT.2.1 _
    _ < ⊤ := hfin

private theorem measurable_fiber_sum_of_continuous_on (hFacts3 : MeasureAndSpanFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover)
    {g : X → ℝ≥0∞} {W : Set X} (hW : ∀ x ∈ W, W ∈ 𝓝[U.Ω] x) (hg : ContinuousOn g W)
    (h0 : ∀ x ∈ U.Ω, x ∉ W → g x = 0) : Measurable fun ξ => ∑' x : U.stableLead ξ, g x := by
  classical
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (hFacts3 n X U hU).1.2.2.2
  refine (hμ g ?_).1
  have hW' : IsOpen (Subtype.val ⁻¹' W : Set U.Ω) := isOpen_iff_mem_nhds.2 fun y hy => by
    have := hW y.1 hy
    rwa [← map_nhds_subtype_val] at this
  have : U.Ω.domRestrict g = (Subtype.val ⁻¹' W : Set U.Ω).piecewise (U.Ω.domRestrict g) 0 := by
    funext y
    by_cases hy : y.1 ∈ W
    · simp [Set.piecewise, hy]
    · simp [Set.piecewise, hy, h0 y.1 y.2 hy]
  rw [this]
  exact ContinuousOn.measurable_piecewise (hg.comp continuous_subtype_val.continuousOn fun y hy => hy)
    continuousOn_const hW'.measurableSet

theorem finite_mass_of_chart_integrals : ChartIntegralCoverReduction := by
  intro additionLawsExistIff common n N X _ U T G hU hcov hG hfin
  have hCovFirst := hcov.1
  have hfinite : ∀ γ, U.mass2 ((T γ).sectionCutoff G) < ⊤ := fun γ =>
    (T γ).section_cutoff_mass_lt_top additionLawsExistIff hU (hCovFirst γ) hG (hfin γ)
  have hCommonApply := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hCovFirst γ).1
  have hmeas : ∀ γ, Measurable fun ξ => ∑' x : U.stableLead ξ, (T γ).sectionCutoff G x := by
    intro γ
    have hPart := (hCovFirst γ).1
    have hVU : (T γ).V.Ω ⊆ U.Ω := by
      obtain ⟨h, -, hEq97, -⟩ := hPart.2.2.1
      rw [hEq97]
      exact fun x hx => hx.1
    refine measurable_fiber_sum_of_continuous_on additionLawsExistIff.mass hU.1 (hCommonApply.2.1 γ)
      ((T γ).continuous_on_section_cutoff additionLawsExistIff.hAddition3 additionLawsExistIff.mass (hCovFirst γ) (hG.mono hVU)) fun x _ hx => ?_
    simp [LocalChart3.sectionCutoff, hx]
  have hae : ∀ᵐ ξ, ξ ∉ U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (T γ).V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 hCommonApply.1
  calc U.mass2 (fun x => ENNReal.ofReal (G x))
      ≤ ∫⁻ ξ, ∑ γ, ∑' x : U.stableLead ξ, (T γ).sectionCutoff G x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [← Summable.tsum_finsetSum fun γ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun x => ?_
        have hx : x.1 ∈ U.Ω := x.2.1
        have hAllInOmega : ∀ γ, x.1 ∈ (T γ).V.Ω := by
          intro γ
          by_contra h
          exact hξ ⟨x.1, ⟨hx, γ, h⟩, x.2.2⟩
        obtain ⟨γ, hball, hι⟩ := hcov.2 x.1 hx hAllInOmega
        have hγ : (T γ).sectionCutoff G x = ENNReal.ofReal (G x) := by
          simp only [LocalChart3.sectionCutoff, hAllInOmega γ, hι, and_self, ite_true]
          rw [radial_cutoff_eq_one_of_dist_le (hCovFirst γ).2.1 (mem_ball.1 hball).le, one_mul]
        rw [← hγ]
        exact Finset.single_le_sum (f := fun γ => (T γ).sectionCutoff G x) (fun _ _ => bot_le)
          (Finset.mem_univ γ)
    _ = ∑ γ, U.mass2 ((T γ).sectionCutoff G) := lintegral_finsetSum _ fun γ _ => hmeas γ
    _ < ⊤ := ENNReal.sum_lt_top.2 fun γ _ => hfinite γ

end ArithmeticCore.MilnorWood2.ArithmeticModel
