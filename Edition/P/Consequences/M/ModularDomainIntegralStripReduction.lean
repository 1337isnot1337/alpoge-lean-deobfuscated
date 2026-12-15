/- Reading edition
Partitions translates of the modular fundamental domain by integer real parts and shifts
the pieces into a unit strip to compare squared norm integrals.
-/

module
public import P.Consequences.S.SquareNormIntegralTranslationInvariance
public import P.Consequences.M.ModularDomainBoundaryNullity
public import P.Consequences.M.ModularDomainTranslateMultiplicity
public import P.Consequences.B.BoundedOverlapLintegralSum

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private lemma continuous_modular_smul (δ : SL(2, ℤ)) : Continuous fun τ : ℍ => δ • τ := by
  simp_rw [ModularGroup.sl_moeb]
  exact continuous_const_smul _

private lemma measurable_set_smul_fd (δ : SL(2, ℤ)) :
    MeasurableSet ((fun τ : ℍ => δ • τ) '' fd) := by
  have : (fun τ : ℍ => δ • τ) '' fd = (fun τ : ℍ => δ⁻¹ • τ) ⁻¹' fd := by
    ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [smul_smul] using hw
    · intro hτ
      exact ⟨δ⁻¹ • τ, hτ, by simp [smul_smul]⟩
  rw [this]
  exact (continuous_modular_smul δ⁻¹).measurable isClosed_fd.measurableSet

private lemma measurable_set_upper_strip (h Y : ℝ) : MeasurableSet (truncatedVerticalStrip h Y) := by
  have hTailBound : Measurable fun τ : ℍ => τ.re := UpperHalfPlane.continuous_re.measurable
  have hMapAux4 : Measurable fun τ : ℍ => τ.im := UpperHalfPlane.continuous_im.measurable
  exact (measurableSet_le measurable_const hTailBound).inter
    ((measurableSet_lt hTailBound measurable_const).inter (measurableSet_le measurable_const hMapAux4))

private instance countableModularGroup : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable

private lemma norm_sq_integral_mono (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : squareNormIntegral g s ≤ squareNormIntegral g t :=
  lintegral_mono_set (Set.image_mono h)

private lemma norm_sq_integral_iUnion_le (g : ℍ → ℂ) (A : ℤ → Set ℍ) :
    squareNormIntegral g (⋃ n, A n) ≤ ∑' n, squareNormIntegral g (A n) := by
  unfold squareNormIntegral
  rw [Set.image_iUnion]
  exact lintegral_iUnion_le _ _

private lemma translate_floor_piece_subset_strip (γ : SL(2, ℤ)) (Y : ℝ) (n : ℤ) :
    (fun τ : ℍ => T ^ (-n) • τ) ''
        ((fun τ : ℍ => γ • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩ {τ | ⌊τ.re⌋ = n}) ⊆
      (fun τ : ℍ => (T ^ (-n) * γ) • τ) '' fd ∩ truncatedVerticalStrip 1 Y := by
  rintro _ ⟨_, ⟨⟨⟨w, hw, rfl⟩, hY⟩, hn⟩, rfl⟩
  replace hY : Y ≤ (γ • w).im := hY
  replace hn : ⌊(γ • w).re⌋ = n := hn
  refine ⟨⟨w, hw, by simp [mul_smul]⟩, ?_, ?_, ?_⟩
  · rw [re_T_zpow_smul]
    have := Int.floor_le (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [re_T_zpow_smul]
    have := Int.lt_floor_add_one (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [im_T_zpow_smul]
    exact hY

theorem strip_integral_comparison : StripBoundOfChangeOfVariables := by
  intro hMLe4 g Y s hg hT hs
  set C : s × ℤ → Set ℍ := fun p =>
    (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd ∩ truncatedVerticalStrip 1 Y with hCEq
  have hPointwise : ∀ γ : s, squareNormIntegral (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
      (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ ∑' n : ℤ, squareNormIntegral g (C (γ, n)) := by
    intro γ
    have hclosed : IsClosed (fd ∩ {τ : ℍ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) :=
      isClosed_fd.inter (isClosed_le continuous_const
        (UpperHalfPlane.continuous_im.comp (continuous_modular_smul _)))
    rw [hMLe4 g γ _ (measurableEmbedding_coe.measurableSet_image.mpr hclosed.measurableSet)]
    have hcover : (fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ⊆
        ⋃ n : ℤ, ((fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩
          {τ | ⌊τ.re⌋ = n}) := by
      rintro _ ⟨w, ⟨hw, hY⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⌊((γ : SL(2, ℤ)) • w).re⌋, ⟨⟨w, hw, rfl⟩, hY⟩, rfl⟩
    refine (norm_sq_integral_mono g hcover).trans ((norm_sq_integral_iUnion_le g _).trans (ENNReal.tsum_le_tsum ?_))
    intro n
    rw [← squareNormIntegral_T_zpow_image g hT (-n)]
    exact norm_sq_integral_mono g (translate_floor_piece_subset_strip _ Y n)
  set ν : Measure ℍ := volume.comap UpperHalfPlane.coe
  have hf : AEMeasurable (fun τ : ℍ => ‖g τ‖ₑ ^ 2) ν :=
    (hg.measurable.enorm.pow_const 2).aemeasurable
  have hCBound2 : ∀ p, MeasurableSet (C p) := fun p =>
    (measurable_set_smul_fd _).inter (measurable_set_upper_strip 1 Y)
  have hCS : ∀ p, C p ⊆ truncatedVerticalStrip 1 Y := fun p => Set.inter_subset_right
  have hae : ∀ᵐ τ ∂ν, {p | τ ∈ C p}.encard ≤ (2 : ℕ) := by
    have h0 := modular_boundary_translates_null
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with τ hτ
    refine (Set.encard_le_encard fun p hp => hp.1).trans ?_
    exact_mod_cast fundamental_domain_overlap_le_two s hs τ hτ
  have hOver := tsum_lintegral_le_mul_of_bounded_overlap hf (measurable_set_upper_strip 1 Y) hCBound2 hCS 2 hae
  calc ∑' γ : s, squareNormIntegral (g ∣[(2 : ℤ)] (γ : SL(2, ℤ))) (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im})
      ≤ ∑' γ : s, ∑' n : ℤ, squareNormIntegral g (C (γ, n)) := ENNReal.tsum_le_tsum hPointwise
    _ = ∑' p : s × ℤ, squareNormIntegral g (C p) := ENNReal.tsum_prod.symm
    _ ≤ 2 * squareNormIntegral g (truncatedVerticalStrip 1 Y) := by
      simp only [squareNormIntegral_eq_lintegral_comap]
      exact_mod_cast hOver

end ArithmeticResults
