/- Reading edition
Proves an area-formula inequality for holomorphic maps on ℂᵍ, bounding fiber sums by
integrals of the squared complex Jacobian determinant times the weight.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces
import P.AbelianHeights.T.ThetaSeriesMeasureTheory

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory

private theorem lintegral_fiber_sum_le_det {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    {h : E → ENNReal} (hh : Measurable h) :
    ∫⁻ y, ∑' x : {x // x ∈ s ∧ f x = y}, h x ∂μ ≤
      ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
  classical
  have hmeas := aemeasurable_fderivWithin μ hs hf'
  set F := hmeas.mk f'
  have hFMeas : Measurable F := hmeas.measurable_mk
  have hAeEq : ∀ᵐ x ∂μ, x ∈ s → f' x = F x := (ae_restrict_iff' hs).1 hmeas.ae_eq_mk
  set Z := toMeasurable μ {x | ¬ (x ∈ s → f' x = F x)} with hZDef
  have hZNull : μ Z = 0 := by
    rw [hZDef, measure_toMeasurable]
    exact hAeEq
  have hZMeas : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hAgree : ∀ x ∈ s, x ∉ Z → f' x = F x := fun x hx hxNotZ => by
    by_contra hNonzero
    exact hxNotZ (subset_toMeasurable μ _ fun hx' => hNonzero (hx' hx))
  set G := (s \ Z) ∩ {x | (F x).det ≠ 0}
  have hGMeas : MeasurableSet G :=
    (hs.diff hZMeas).inter
      ((ContinuousLinearMap.continuous_det.measurable.comp hFMeas) (measurableSet_singleton 0).compl)
  have hGSub : G ⊆ s := fun x hx => hx.1.1
  have hDetNe : ∀ x ∈ G, (f' x).det ≠ 0 := fun x hx => by
    rw [hAgree x hx.1.1 hx.1.2]
    exact hx.2
  have hdiff : DifferentiableOn ℝ f s := fun x hx => (hf' x hx).differentiableWithinAt
  have hImageNull : μ (f '' (s ∩ Z) ∪ f '' {x | x ∈ s ∧ (f' x).det = 0}) = 0 := by
    refine measure_union_null ?_ ?_
    · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
        (hdiff.mono Set.inter_subset_left) (measure_mono_null Set.inter_subset_right hZNull)
    · exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
        (fun x hx => (hf' x hx.1).mono fun y hy => hy.1) fun x hx => hx.2
  have hAvoidBadImage : ∀ y, y ∉ f '' (s ∩ Z) ∪ f '' {x | x ∈ s ∧ (f' x).det = 0} →
      ∀ x, x ∈ s → f x = y → x ∈ G := by
    intro y hy x hx hxy
    by_contra hPairMem9
    apply hy
    by_cases hxNotZ : x ∈ Z
    · exact Or.inl ⟨x, ⟨hx, hxNotZ⟩, hxy⟩
    · refine Or.inr ⟨x, ⟨hx, ?_⟩, hxy⟩
      rw [hAgree x hx hxNotZ]
      by_contra hDetOne5
      exact hPairMem9 ⟨⟨hx, hxNotZ⟩, hDetOne5⟩
  have hDerivWithin : ∀ x ∈ G, HasFDerivWithinAt f (f' x) G x := fun x hx => (hf' x (hGSub hx)).mono hGSub
  obtain ⟨t, A, htd, htm, hst, hA, hAEqDeriv⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f G f' hDerivWithin
      (fun B => (‖B.inverse‖₊ + 1)⁻¹) (fun B => inv_ne_zero (by positivity))
  let P : ℕ → Set E := fun n => G ∩ t n
  have hPMeas : ∀ n, MeasurableSet (P n) := fun n => hGMeas.inter (htm n)
  have hDisjoint : Pairwise fun m n => Disjoint (P m) (P n) := fun m n hmn =>
    (htd hmn).mono Set.inter_subset_right Set.inter_subset_right
  have hPUnion : (⋃ n, P n) = G := by
    ext x
    simp only [P, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨n, hx, _⟩ => hx, fun hx => (Set.mem_iUnion.1 (hst hx)).imp fun n hn => ⟨hx, hn⟩⟩
  have hinj : ∀ n, Set.InjOn f (P n) := by
    intro n
    rcases (P n).eq_empty_or_nonempty with hPe | ⟨x₀, hx₀⟩
    · rw [hPe]
      exact Set.injOn_empty f
    obtain ⟨y, hy, hAEq⟩ := hAEqDeriv ⟨x₀, hx₀.1⟩ n
    have hdy : LinearMap.det ((A n : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 := by
      rw [hAEq]
      exact hDetNe y hy
    let e : E ≃L[ℝ] E := (LinearMap.equivOfDetNeZero _ hdy).toContinuousLinearEquiv
    have he : (e : E →L[ℝ] E) = A n := by
      ext x
      rfl
    have happ := hA n
    rw [← he, ContinuousLinearMap.inverse_equiv] at happ
    refine happ.injOn ?_
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      have hpos : 0 < ‖(e.symm : E →L[ℝ] E)‖₊ := by
        rw [pos_iff_ne_zero, ne_eq, nnnorm_eq_zero]
        intro h0
        obtain ⟨x, hx⟩ := exists_ne (0 : E)
        apply hx
        have := congrArg (fun B : E →L[ℝ] E => B (e x)) h0
        simpa using this
      exact (inv_lt_inv₀ (by positivity) hpos).2 (lt_add_one _)
  have hPDeriv : ∀ n, ∀ x ∈ P n, HasFDerivWithinAt f (f' x) (P n) x :=
    fun n x hx => (hDerivWithin x hx.1).mono Set.inter_subset_left
  have hEmbed : ∀ n, MeasurableEmbedding ((P n).domRestrict f) :=
    fun n => measurableEmbedding_of_fderivWithin (hPMeas n) (hPDeriv n) (hinj n)
  let Q : ℕ → E → ENNReal := fun n => Function.extend ((P n).domRestrict f) (fun x => h x) 0
  have hQMeas : ∀ n, Measurable (Q n) := fun n =>
    (hEmbed n).measurable_extend (hh.comp measurable_subtype_coe) measurable_const
  have hQComp : ∀ n, ∀ x (hx : x ∈ P n), Q n (f x) = h x := fun n x hx =>
    (hEmbed n).injective.extend_apply (fun x => h x) 0 ⟨x, hx⟩
  have hQZeroOff : ∀ n y, y ∉ f '' P n → Q n y = 0 := fun n y hy => by
    refine (Function.extend_apply' _ _ _ ?_).trans rfl
    rintro ⟨⟨x, hx⟩, hxy⟩
    exact hy ⟨x, hx, hxy⟩
  have hQIntegral : ∀ n, ∫⁻ y, Q n y ∂μ = ∫⁻ x in P n, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
    intro n
    have hind : Q n = (f '' P n).indicator (Q n) := by
      funext y
      by_cases hy : y ∈ f '' P n
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hQZeroOff n y hy]
    rw [hind, lintegral_indicator (measurable_image_of_fderivWithin (hPMeas n) (hPDeriv n) (hinj n)),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hPMeas n) (hPDeriv n) (hinj n)]
    refine setLIntegral_congr_fun (hPMeas n) fun x hx => ?_
    rw [hQComp n x hx]
  have key : ∀ᵐ y ∂μ, ∑' x : {x // x ∈ s ∧ f x = y}, h x ≤ ∑' n, Q n y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hImageNull] with y hy
    have hG : ∀ x : {x // x ∈ s ∧ f x = y}, ∃ n, (x : E) ∈ P n := fun x =>
      (Set.mem_iUnion.1 (hPUnion.symm ▸ hAvoidBadImage y hy x x.2.1 x.2.2 : (x : E) ∈ ⋃ n, P n))
    choose ψ hψ using hG
    have hPsiInj : Function.Injective ψ := by
      intro a b hab
      apply Subtype.ext
      refine hinj (ψ a) (hψ a) (hab ▸ hψ b) ?_
      rw [a.2.2, b.2.2]
    calc ∑' x : {x // x ∈ s ∧ f x = y}, h x = ∑' x : {x // x ∈ s ∧ f x = y}, Q (ψ x) y := by
          refine tsum_congr fun x => ?_
          have hx := hQComp (ψ x) x (hψ x)
          rw [x.2.2] at hx
          exact hx.symm
      _ ≤ ∑' n, Q n y := ENNReal.tsum_comp_le_tsum_of_injective hPsiInj fun n => Q n y
  calc ∫⁻ y, ∑' x : {x // x ∈ s ∧ f x = y}, h x ∂μ ≤ ∫⁻ y, ∑' n, Q n y ∂μ := lintegral_mono_ae key
    _ = ∑' n, ∫⁻ y, Q n y ∂μ := lintegral_tsum fun n => (hQMeas n).aemeasurable
    _ = ∑' n, ∫⁻ x in P n, ENNReal.ofReal |(f' x).det| * h x ∂μ := tsum_congr hQIntegral
    _ = ∫⁻ x in ⋃ n, P n, ENNReal.ofReal |(f' x).det| * h x ∂μ := (lintegral_iUnion hPMeas hDisjoint _).symm
    _ = ∫⁻ x in G, ENNReal.ofReal |(f' x).det| * h x ∂μ := by rw [hPUnion]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * h x ∂μ := lintegral_mono_set hGSub

private theorem real_det_eq_complex_det_sq {g : ℕ} {X : (Fin g → ℂ) → Fin g → ℂ}
    {u : Fin g → ℂ} (hX : DifferentiableAt ℂ X u) :
    ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| =
      (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 := by
  have hJacobianEq : (Matrix.of fun j k : Fin g => fderiv ℂ (fun v => X v j) u (Pi.single k 1)) =
      Matrix.of fun j k : Fin g => fderiv ℂ X u (Pi.single k 1) j := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hasFDerivAt_pi'.1 hX.hasFDerivAt j).fderiv]
    rfl
  rw [ThetaAnalysis.det_restrictScalars_eq_normSq, ← hJacobianEq,
    abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

theorem holomorphic_area_formula_bound : areaFormulaInequality := by
  intro g U A X H hU hA hX hH
  classical
  have hs : MeasurableSet (U ∩ A) := hU.measurableSet.inter hA
  have hXDiff : ∀ u ∈ U, DifferentiableAt ℂ X u := fun u hu =>
    (hX u hu).differentiableAt (hU.mem_nhds hu)
  have hD : ∀ u ∈ U ∩ A, HasFDerivWithinAt X ((fderiv ℂ X u).restrictScalars ℝ) (U ∩ A) u :=
    fun u hu => ((hXDiff u hu.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  let h : (Fin g → ℂ) → ENNReal := U.piecewise (fun u => (‖H u‖₊ : ENNReal) ^ 2) 0
  have hcont : Continuous fun w : ℂ => (‖w‖₊ : ENNReal) ^ 2 :=
    (ENNReal.continuous_pow 2).comp (ENNReal.continuous_coe.comp continuous_nnnorm)
  have hh : Measurable h :=
    ContinuousOn.measurable_piecewise (hcont.comp_continuousOn hH) continuousOn_const
      hU.measurableSet
  have hAreaFormula := lintegral_fiber_sum_le_det volume hs hD hh
  calc ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2
      = ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, h u := by
        refine lintegral_congr fun z => tsum_congr fun u => ?_
        simp only [h, Set.piecewise_eq_of_mem _ _ _ u.2.1.1]
    _ ≤ _ := hAreaFormula
    _ = _ := by
        refine setLIntegral_congr_fun hs fun u hu => ?_
        rw [real_det_eq_complex_det_sq (hXDiff u hu.1)]
        simp only [h, Set.piecewise_eq_of_mem _ _ _ hu.1]

end ArithmeticCore.AbelianHeights2
