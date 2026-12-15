/- Reading edition
Identifies the Euclidean plane with ℂ by a linear isometry, transfers lines, circles,
rational distances and noncollinearity across it, and deduces planar configuration results
from complex ones.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Complex AuxiliaryLemmas

private def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm

private theorem preimage_line_or_circle {Γ : Set ℂ} (h : IsComplexLineOrCircle Γ) :
    IsLineOrCircle (planeToComplex ⁻¹' Γ) := by
  rcases h with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
  · refine Or.inl ⟨a, b, c, hab, ?_⟩
    ext p
    simp [euclideanLine, complexLine, planeToComplex]
  · refine Or.inr ⟨planeToComplex.symm c, r, hr, ?_⟩
    ext p
    rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← planeToComplex.dist_map,
      planeToComplex.apply_symm_apply]

private theorem rationalDistances_of_complex_image {b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)}
    (h : BoundedDistancesTo b (planeToComplex '' T) (planeToComplex ∘ p)) : BoundedDistancesTo b T p := by
  intro z hz i
  obtain ⟨t, ht, hd⟩ := h _ (Set.mem_image_of_mem _ hz) i
  exact ⟨t, ht, by rwa [Function.comp_apply, planeToComplex.dist_map] at hd⟩

private theorem collinear_image_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) {s : Set E} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using collinear_empty ℝ F
  obtain ⟨v, hWitness⟩ := (collinear_iff_of_mem hp₀).1 hs
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp₀)).2 ⟨f v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hWitness p hp
  exact ⟨r, by simp⟩

private theorem complex_transfer_of_config {g : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)} (h : TwentyPointConfiguration g S p) :
    HasRationalComplexDistances (planeToComplex '' S) ∧
      BoundedPointConfiguration g (planeToComplex '' S) (planeToComplex ∘ p) ∧
      ¬ Collinear ℝ {(planeToComplex ∘ p) 0, (planeToComplex ∘ p) 1, (planeToComplex ∘ p) 2} := by
  obtain ⟨hRS, ⟨hinj, hmem, hdist⟩, hcol⟩ := h
  refine ⟨?_, ⟨planeToComplex.injective.comp hinj, fun i ↦ Set.mem_image_of_mem _ (hmem i),
    fun i j ↦ ?_⟩, fun hc ↦ hcol ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hRS z hz w hw
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  · obtain ⟨t, ht, hd⟩ := hdist i j
    exact ⟨t, ht, by rw [Function.comp_apply, Function.comp_apply, planeToComplex.dist_map, hd]⟩
  · have := collinear_image_linearMap planeToComplex.symm.toLinearEquiv.toLinearMap hc
    simpa [Set.image_insert_eq] using this

theorem config_bounds_from_complex : ExceptionalDistancePlaneTransfer := by
  intro G
  constructor
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := complex_transfer_of_config h
    rcases hC g _ _ hR hB hcol with hN | ⟨Γ, hΓ, ⟨e, he⟩, hN⟩
    · exact Or.inl (rationalDistances_of_complex_image hN)
    · refine Or.inr ⟨_, preimage_line_or_circle hΓ, ⟨e, fun k ↦ he k⟩, rationalDistances_of_complex_image ?_⟩
      intro z hz i
      refine hN z ?_ i
      obtain ⟨w, ⟨hw, hValMem3⟩, rfl⟩ := hz
      exact ⟨Set.mem_image_of_mem _ hw, hValMem3⟩
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := complex_transfer_of_config h
    rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard⟩ | hN
    · refine Or.inl ⟨_, preimage_line_or_circle hΓ, ?_⟩
      rw [← planeToComplex.injective.injOn.encard_image]
      refine le_trans (Set.encard_le_encard ?_) hcard
      rintro _ ⟨w, ⟨hw, hValMem3⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, hValMem3⟩
    · exact Or.inr (rationalDistances_of_complex_image hN)

theorem config_curve_from_complex : BoundedExceptionPlaneTransfer := by
  intro G hC g S p h
  obtain ⟨hR, hB, hcol⟩ := complex_transfer_of_config h
  rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard, hN⟩ | hN
  · have hsub : planeToComplex '' (S \ planeToComplex ⁻¹' Γ) ⊆ planeToComplex '' S \ Γ := by
      rintro _ ⟨w, ⟨hw, hValMem3⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, hValMem3⟩
    refine Or.inl ⟨_, preimage_line_or_circle hΓ, ?_, rationalDistances_of_complex_image fun z hz i =>
      hN z (hsub hz) i⟩
    rw [← planeToComplex.injective.injOn.encard_image]
    exact le_trans (Set.encard_le_encard hsub) hcard
  · exact Or.inr (rationalDistances_of_complex_image hN)

end ArithmeticResults.HomogeneousMap
