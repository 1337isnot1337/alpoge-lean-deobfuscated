/- Reading edition
Shows the squared-norm integral over upper half-plane regions is a lintegral for the
pulled-back measure, and is unchanged under integer translations when the integrand is
1-periodic.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm ENNReal

theorem squareNormIntegral_eq_lintegral_comap (g : ℍ → ℂ) (s : Set ℍ) :
    squareNormIntegral g s = ∫⁻ τ in s, ‖g τ‖ₑ ^ 2 ∂(volume.comap UpperHalfPlane.coe) := by
  have hμ : (volume : Measure ℂ).restrict (((↑) : ℍ → ℂ) '' s) =
      ((volume.comap UpperHalfPlane.coe).restrict s).map UpperHalfPlane.coe := by
    rw [← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
      ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.restrict_map,
      Set.preimage_image_eq _ measurableEmbedding_coe.injective]
  rw [squareNormIntegral, hμ, measurableEmbedding_coe.lintegral_map]
  simp only [ofComplex_apply]

private lemma measurable_T_zpow_smul (n : ℤ) : Measurable fun τ : ℍ => T ^ n • τ := by
  rw [← measurableEmbedding_coe.measurable_comp_iff]
  have h : (UpperHalfPlane.coe ∘ fun τ : ℍ => T ^ n • τ) = fun τ : ℍ => (τ : ℂ) + n :=
    funext fun τ => coe_T_zpow_smul_eq τ
  rw [h]
  exact measurable_coe.add_const _

private lemma measurableEmbedding_T_zpow_smul (n : ℤ) :
    MeasurableEmbedding fun τ : ℍ => T ^ n • τ := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun τ : ℍ => T ^ (-n) • τ)
    (measurable_T_zpow_smul n) ?_ (measurable_T_zpow_smul (-n)) ?_
  · have : Set.range (fun τ : ℍ => T ^ n • τ) = Set.univ :=
      Set.range_eq_univ.2 fun σ => ⟨T ^ (-n) • σ, by simp [smul_smul]⟩
    rw [this]
    exact MeasurableSet.univ
  · intro τ
    simp [smul_smul]

private lemma measurePreserving_T_zpow_smul (n : ℤ) :
    MeasurePreserving (fun τ : ℍ => T ^ n • τ) (volume.comap UpperHalfPlane.coe)
      (volume.comap UpperHalfPlane.coe) := by
  refine ⟨measurable_T_zpow_smul n, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_T_zpow_smul n) hA, measurableEmbedding_coe.comap_apply,
    measurableEmbedding_coe.comap_apply]
  have hLevelSet : ((↑) : ℍ → ℂ) '' ((fun τ : ℍ => T ^ n • τ) ⁻¹' A) =
      (fun z : ℂ => z + n) ⁻¹' (((↑) : ℍ → ℂ) '' A) := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨T ^ n • τ, hτ, coe_T_zpow_smul_eq τ⟩
    · rintro ⟨σ, hσ, hz⟩
      have hMapAux4 : 0 < z.im := by
        have := σ.im_pos
        rw [← coe_im, hz] at this
        simpa using this
      refine ⟨⟨z, hMapAux4⟩, ?_, rfl⟩
      show T ^ n • (⟨z, hMapAux4⟩ : ℍ) ∈ A
      have heq : T ^ n • (⟨z, hMapAux4⟩ : ℍ) = σ := by
        apply UpperHalfPlane.ext
        rw [coe_T_zpow_smul_eq, hz]
      rw [heq]
      exact hσ
  rw [hLevelSet, measure_preimage_add_right]

private lemma periodic_apply_T_zpow_smul (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (τ : ℍ) :
    g (T ^ n • τ) = g τ := by
  induction n using Int.induction_on generalizing τ with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_smul, ih, hg]
  | pred k ih =>
    rw [zpow_sub_one, mul_smul, ih, ← hg (T⁻¹ • τ), smul_inv_smul]

theorem squareNormIntegral_T_zpow_image (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (s : Set ℍ) :
    squareNormIntegral g ((fun τ => T ^ n • τ) '' s) = squareNormIntegral g s := by
  rw [squareNormIntegral_eq_lintegral_comap, squareNormIntegral_eq_lintegral_comap,
    ← (measurePreserving_T_zpow_smul n).setLIntegral_comp_emb (measurableEmbedding_T_zpow_smul n)]
  simp only [periodic_apply_T_zpow_smul g hg n]

end ArithmeticResults
