/- Reading edition
Normalizes two distinct points to zero and one, identifies collinearity with real
normalized coordinates, and transfers the assumed bound with an increment of one.
-/

module
public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

private theorem rational_distances_normalized_image {S : Set ℂ} (hS : HasRationalComplexDistances S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    HasRationalComplexDistances ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem normalized_im_eq_zero_of_collinear {T : Set ℂ} (hT : Collinear ℝ T) {O U z : ℂ}
    (hO : O ∈ T) (hU : U ∈ T) (hONeU : O ≠ U) (hz : z ∈ T) : ((z - O) / (U - O)).im = 0 := by
  obtain ⟨v, hvSpan⟩ := (collinear_iff_of_mem hO).1 hT
  obtain ⟨r, hr⟩ := hvSpan z hz
  obtain ⟨s, hs⟩ := hvSpan U hU
  have hsvNe : (s : ℂ) * v ≠ 0 := by
    have hd := sub_ne_zero.2 hONeU.symm
    rwa [hs, vadd_eq_add, add_sub_cancel_right, Complex.real_smul] at hd
  have hvNe : v ≠ 0 := right_ne_zero_of_mul hsvNe
  rw [hr, hs, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
    Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ hvNe, ← Complex.ofReal_div,
    Complex.ofReal_im]

private theorem eq_real_smul_of_normalized_im_zero {O U z : ℂ} (hONeU : O ≠ U)
    (hz : ((z - O) / (U - O)).im = 0) : z = ((z - O) / (U - O)).re • (U - O) + O := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 hONeU.symm
  have hReal : (((z - O) / (U - O)).re : ℂ) = (z - O) / (U - O) :=
    Complex.ext (by simp) (by simp [hz])
  rw [Complex.real_smul, hReal, div_mul_cancel₀ _ hd, sub_add_cancel]

theorem collinear_bound_of_normalized_bound : CollinearFromOffAxis := by
  intro B hPremise S T hS hTS hB hT
  have hBLtCard : (B : ℕ∞) < T.encard := (ENat.natCast_lt_natCast.2 B.lt_succ_self).trans hB
  have hOneLtCard : 1 < T.encard := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left 1 B) hB
  obtain ⟨O, hOMem, U, hUT, hONeU⟩ := Set.one_lt_encard_iff_nontrivial.1 hOneLtCard
  have hd : U - O ≠ 0 := sub_ne_zero.2 hONeU.symm
  set φ : ℂ → ℂ := fun z ↦ (z - O) / (U - O) with hφ
  have hinj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  refine ⟨{z ∈ S | (φ z).im = 0}, Set.sep_subset _ _, ?_, ?_⟩
  · have hBLtReal : (B : ℕ∞) < {w ∈ φ '' S | w.im = 0}.encard := by
      refine hBLtCard.trans_le ((hinj.injOn.encard_image).symm.le.trans (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hTS hz, rfl⟩, normalized_im_eq_zero_of_collinear hT hOMem hUT hONeU hz⟩
    have h0 : (0 : ℂ) ∈ φ '' S := ⟨O, hTS hOMem, by simp [hφ]⟩
    have h1 : (1 : ℂ) ∈ φ '' S := ⟨U, hTS hUT, div_self hd⟩
    calc (S \ {z ∈ S | (φ z).im = 0}).encard
        = (φ '' (S \ {z ∈ S | (φ z).im = 0})).encard := (hinj.injOn.encard_image).symm
      _ ≤ {w ∈ φ '' S | w.im ≠ 0}.encard := by
          refine Set.encard_le_encard ?_
          rintro _ ⟨z, ⟨hzMem39, hz⟩, rfl⟩
          exact ⟨⟨z, hzMem39, rfl⟩, fun h ↦ hz ⟨hzMem39, h⟩⟩
      _ ≤ 4 := hPremise _ (rational_distances_normalized_image hS (hTS hOMem) (hTS hUT)) h0 h1 hBLtReal
  · refine collinear_iff_exists_forall_eq_smul_vadd _ |>.2 ⟨O, U - O, fun z hz ↦ ?_⟩
    exact ⟨(φ z).re, eq_real_smul_of_normalized_im_zero hONeU hz.2⟩

end ArithmeticResults.HyperellipticHeights
