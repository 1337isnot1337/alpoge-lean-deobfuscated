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
    (hO : O ∈ T) (hU : U ∈ T) (hBlockU : O ≠ U) (hz : z ∈ T) : ((z - O) / (U - O)).im = 0 := by
  obtain ⟨v, hWitness⟩ := (collinear_iff_of_mem hO).1 hT
  obtain ⟨r, hr⟩ := hWitness z hz
  obtain ⟨s, hs⟩ := hWitness U hU
  have hSqrtPos : (s : ℂ) * v ≠ 0 := by
    have hd := sub_ne_zero.2 hBlockU.symm
    rwa [hs, vadd_eq_add, add_sub_cancel_right, Complex.real_smul] at hd
  have hNz2 : v ≠ 0 := right_ne_zero_of_mul hSqrtPos
  rw [hr, hs, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
    Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ hNz2, ← Complex.ofReal_div,
    Complex.ofReal_im]

private theorem eq_real_smul_of_normalized_im_zero {O U z : ℂ} (hBlockU : O ≠ U)
    (hz : ((z - O) / (U - O)).im = 0) : z = ((z - O) / (U - O)).re • (U - O) + O := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 hBlockU.symm
  have hTailBound : (((z - O) / (U - O)).re : ℂ) = (z - O) / (U - O) :=
    Complex.ext (by simp) (by simp [hz])
  rw [Complex.real_smul, hTailBound, div_mul_cancel₀ _ hd, sub_add_cancel]

theorem collinear_bound_of_normalized_bound : CollinearFromOffAxis := by
  intro B hProj7 S T hS hTS hB hT
  have hMulT : (B : ℕ∞) < T.encard := (ENat.natCast_lt_natCast.2 B.lt_succ_self).trans hB
  have hOneLeTPow : 1 < T.encard := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left 1 B) hB
  obtain ⟨O, hTerm, U, hUT, hBlockU⟩ := Set.one_lt_encard_iff_nontrivial.1 hOneLeTPow
  have hd : U - O ≠ 0 := sub_ne_zero.2 hBlockU.symm
  set φ : ℂ → ℂ := fun z ↦ (z - O) / (U - O) with hφ
  have hinj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  refine ⟨{z ∈ S | (φ z).im = 0}, Set.sep_subset _ _, ?_, ?_⟩
  · have hNormProd : (B : ℕ∞) < {w ∈ φ '' S | w.im = 0}.encard := by
      refine hMulT.trans_le ((hinj.injOn.encard_image).symm.le.trans (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hTS hz, rfl⟩, normalized_im_eq_zero_of_collinear hT hTerm hUT hBlockU hz⟩
    have h0 : (0 : ℂ) ∈ φ '' S := ⟨O, hTS hTerm, by simp [hφ]⟩
    have h1 : (1 : ℂ) ∈ φ '' S := ⟨U, hTS hUT, div_self hd⟩
    calc (S \ {z ∈ S | (φ z).im = 0}).encard
        = (φ '' (S \ {z ∈ S | (φ z).im = 0})).encard := (hinj.injOn.encard_image).symm
      _ ≤ {w ∈ φ '' S | w.im ≠ 0}.encard := by
          refine Set.encard_le_encard ?_
          rintro _ ⟨z, ⟨hzLeS, hz⟩, rfl⟩
          exact ⟨⟨z, hzLeS, rfl⟩, fun h ↦ hz ⟨hzLeS, h⟩⟩
      _ ≤ 4 := hProj7 _ (rational_distances_normalized_image hS (hTS hTerm) (hTS hUT)) h0 h1 hNormProd
  · refine collinear_iff_exists_forall_eq_smul_vadd _ |>.2 ⟨O, U - O, fun z hz ↦ ?_⟩
    exact ⟨(φ z).re, eq_real_smul_of_normalized_im_zero hBlockU hz.2⟩

end ArithmeticResults.HyperellipticHeights
