/- Reading edition
Transfers rational distances and bounds on collinear or cospherical subsets through
complex embeddings to derive a concentration bound with threshold B + N + 1.
-/

module

public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Module ArithmeticResults.ConjugateSquareBounds ComplexConjugate

private lemma rational_distances_affine_image {S : Set ℂ} (hS : HasRationalComplexDistances S)
    {α : ℂ} (β : ℂ) {r : ℚ} (hα : ‖α‖ = r) :
    HasRationalComplexDistances ((fun z ↦ α * z + β) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  obtain ⟨q, hq⟩ := hS z hz z' hz'
  exact ⟨r * q, by rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hα, hq]; push_cast; ring⟩

variable {K : Type} [Field K] [NumberField K]

private lemma conjugate_distances_of_preimage {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) {S : Set ℂ} (hS : HasRationalComplexDistances S) :
    HasRationalSquareNormDifferences3 σ (τ ⁻¹' S) := by
  intro x hx y hy
  obtain ⟨q, hq⟩ := hS _ hx _ hy
  refine ⟨q, τ.injective ?_⟩
  rw [map_mul, hτ, Complex.mul_conj', map_sub, hq, map_pow, map_ratCast]
  push_cast
  rfl

private lemma conjugate_locus_bound_of_affine_image {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) (hC : ConicEquationLineOrCircle) {S : Set ℂ} {α β : ℂ} (hα : α ≠ 0)
    {B : ℕ} (hUpper : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B) :
    BoundedBilinearIntersections σ (τ ⁻¹' ((fun z ↦ α * z + β) '' S)) B := by
  intro a b c d hNonzero
  have hne' : (τ a, τ b, τ c, τ d) ≠ (0, 0, 0, 0) := by
    contrapose! hNonzero
    simp only [Prod.mk.injEq, map_eq_zero_iff τ τ.injective] at hNonzero ⊢
    exact hNonzero
  let T := {z ∈ S | τ a * (α * z + β) * conj (α * z + β) + τ b * (α * z + β) +
    τ c * conj (α * z + β) + τ d = 0}
  have hT : T.encard ≤ B :=
    hUpper T (Set.sep_subset _ _) (hC α β _ _ _ _ T hα hne' fun z hz ↦ hz.2)
  refine le_trans ?_ hT
  rw [← τ.injective.encard_image]
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (fun z ↦ α * z + β) T)
  rintro _ ⟨x, ⟨⟨z, hz, hzx⟩, hx⟩, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, hzx⟩
  have h := congrArg τ hx
  simp only [map_add, map_mul, hτ, map_zero] at h
  simp only at hzx
  rw [hzx]
  exact h

theorem complex_concentration_reduction : ComplexDistanceReduction := by
  intro hU hQ hI hC B N hCB hEval6 S hS hlt
  by_cases hNoSub : ∃ T ⊆ S, B < T.encard ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)
  · obtain ⟨T, hTS, hT, hKey6⟩ := hNoSub
    exact hEval6 S T hS hTS hT hKey6
  exfalso
  have hUpper : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B :=
    fun T hTS h ↦ not_lt.1 fun hB ↦ hNoSub ⟨T, hTS, hB, h⟩
  have hB : (B : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : B ≤ B + N + 1)) hlt
  have hN : (N : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : N ≤ B + N + 1)) hlt
  obtain ⟨U, O, hU', hO, hTotalBound8⟩ := Set.one_lt_encard_iff.1
    (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ B + N + 1)) hlt)
  set α : ℂ := (U - O)⁻¹ with hAlphaEq2
  have hα : α ≠ 0 := inv_ne_zero (sub_ne_zero.2 hTotalBound8)
  let w : ℂ → ℂ := fun z ↦ α * z + (-O * α)
  have hAlphaMul : α * (U - O) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 hTotalBound8)
  have hw : Function.Injective w := fun z z' h ↦ mul_left_cancel₀ hα (add_right_cancel h)
  obtain ⟨q, hq⟩ := hS U hU' O hO
  have hS₁ : HasRationalComplexDistances (w '' S) :=
    rational_distances_affine_image hS (-O * α) (r := q⁻¹) (by
      rw [hAlphaEq2, norm_inv, hq]; push_cast; rfl)
  by_cases hNormProd : ∀ z ∈ S, (w z).im = 0
  · refine hB.not_ge (hUpper S subset_rfl (hC α (-O * α) 0 1 (-1) 0 S hα (by simp) ?_))
    intro z hz
    rw [Complex.conj_eq_iff_im.2 (hNormProd z hz)]
    ring
  obtain ⟨z₀, hz₀, hIndexEq10⟩ := not_forall₂.1 hNormProd
  have h0 : (0 : ℂ) ∈ w '' S := ⟨O, hO, by simp only [w]; ring⟩
  have h1 : (1 : ℂ) ∈ w '' S := ⟨U, hU', by simp only [w]; linear_combination hAlphaMul⟩
  obtain ⟨k, hk, hParamBound2⟩ := hU _ hS₁ h0 h1 ⟨w z₀, ⟨z₀, hz₀, rfl⟩, hIndexEq10⟩
  obtain ⟨K, _, _, σ, τ, hτ, hfix, hsurj⟩ := hQ k hk
  have hrange : w '' S ⊆ Set.range τ := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := hParamBound2 u hu
    exact hsurj a b
  have hInvol4 : ∀ x, σ (σ x) = x := fun x ↦ τ.injective (by rw [hτ, hτ, Complex.conj_conj])
  obtain ⟨x₀, hx₀⟩ := hrange ⟨z₀, hz₀, rfl⟩
  have hMoved : ∃ x, σ x ≠ x := ⟨x₀, fun h ↦ hIndexEq10 (Complex.conj_eq_iff_im.1 (by
    rw [← hx₀, ← hτ, h]))⟩
  have hcard : (τ ⁻¹' (w '' S)).encard = S.encard := by
    rw [← τ.injective.encard_image, Set.image_preimage_eq_of_subset hrange, hw.encard_image]
  refine hN.not_ge (hcard ▸ hCB K σ _ (hI K σ hInvol4 hfix hMoved) (conjugate_distances_of_preimage hτ hS₁)
    (conjugate_locus_bound_of_affine_image hτ hC hα hUpper))

end ArithmeticResults.HyperellipticHeights
