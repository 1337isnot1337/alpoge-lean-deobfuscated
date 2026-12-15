/- Reading edition
Shows the cross ratio map fixing three distinct points is injective, composes correctly,
and preserves conjugate square differences and bilinear point bounds, via explicit
expansion of bilinear equations.
-/

module
public import P.Consequences.C.CrossRatioSmallHeightCover

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open ArithmeticResults.ConjugateSquareBounds

variable {K : Type} [Field K]

private lemma cross_ratio_sub {a b c z w : K} (hab : a ≠ b) (hz : z ≠ c) (hw : w ≠ c) :
    crossRatio2 a b c z - crossRatio2 a b c w =
      (a - c) * (b - c) / (a - b) * (z - w) / ((z - c) * (w - c)) := by
  have h₁ : a - b ≠ 0 := sub_ne_zero.2 hab
  have h₂ : z - c ≠ 0 := sub_ne_zero.2 hz
  have h₃ : w - c ≠ 0 := sub_ne_zero.2 hw
  unfold crossRatio2
  field_simp
  ring

private lemma cross_ratio_injOn {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Set.InjOn (crossRatio2 a b c) {c}ᶜ := by
  intro z hz w hw h
  rw [Set.mem_compl_singleton_iff] at hz hw
  have key := cross_ratio_sub hab hz hw
  rw [h, sub_self, eq_comm] at key
  simpa [sub_eq_zero, hab, hac, hbc, hz, hw] using key

private lemma cross_ratio_comp {a b c a' b' c' z : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ≠ c) (hb' : b' ≠ c) (hc' : c' ≠ c) (hz : z ≠ c) :
    crossRatio2 (crossRatio2 a b c a') (crossRatio2 a b c b') (crossRatio2 a b c c') (crossRatio2 a b c z) =
      crossRatio2 a' b' c' z := by
  rcases eq_or_ne a' b' with rfl | hab'
  · simp only [crossRatio2.eq_1 (crossRatio2 a b c a'), crossRatio2.eq_1 a', sub_self, zero_mul, div_zero]
  rcases eq_or_ne z c' with rfl | hcAux5
  · simp only [crossRatio2.eq_1 (crossRatio2 a b c a'), crossRatio2.eq_1 a', sub_self, mul_zero, div_zero]
  rw [crossRatio2.eq_1 (crossRatio2 a b c a'), crossRatio2.eq_1 a', cross_ratio_sub hab ha' hc',
    cross_ratio_sub hab hz hb', cross_ratio_sub hab ha' hb', cross_ratio_sub hab hz hc']
  have := sub_ne_zero.2 hab
  have := sub_ne_zero.2 hac
  have := sub_ne_zero.2 hbc
  have := sub_ne_zero.2 ha'
  have := sub_ne_zero.2 hb'
  have := sub_ne_zero.2 hc'
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hab'
  have := sub_ne_zero.2 hcAux5
  field_simp

private lemma square_differences_image [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} (hab : a ≠ b)
    (hS : HasRationalSquareNormDifferences3 σ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    HasRationalSquareNormDifferences3 σ (crossRatio2 a b c '' (S \ {c})) := by
  rintro _ ⟨z, ⟨hzMem42, hz⟩, rfl⟩ _ ⟨w, ⟨hwMem, hw⟩, rfl⟩
  obtain ⟨p, hp⟩ := hS a ha c hc
  obtain ⟨q, hq⟩ := hS b hb c hc
  obtain ⟨r, hr⟩ := hS a ha b hb
  obtain ⟨s, hs⟩ := hS z hzMem42 w hwMem
  obtain ⟨t, ht⟩ := hS z hzMem42 c hc
  obtain ⟨u, hu⟩ := hS w hwMem c hc
  refine ⟨p * q * s / (r * t * u), ?_⟩
  rw [cross_ratio_sub hab hz hw]
  simp only [map_div₀, map_mul]
  calc _ = (a - c) * σ (a - c) * ((b - c) * σ (b - c)) * ((z - w) * σ (z - w)) /
        ((a - b) * σ (a - b) * ((z - c) * σ (z - c)) * ((w - c) * σ (w - c))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hp, hq, hr, hs, ht, hu]; push_cast; ring

private lemma bilinear_cross_ratio_expand {α α' b c b' c' z w x x' A B C D : K}
    (hx : x = α * (z - b) / (z - c)) (hx' : x' = α' * (w - b') / (w - c')) (hz : z ≠ c)
    (hw : w ≠ c') :
    (z - c) * (w - c') * (A * x * x' + B * x + C * x' + D) =
      (A * α * α' + B * α + C * α' + D) * z * w +
        -(A * α * α' * b' + B * α * c' + C * α' * b' + D * c') * z +
        -(A * α * α' * b + B * α * b + C * α' * c + D * c) * w +
        (A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c') := by
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hw
  subst hx hx'
  field_simp
  ring

private lemma coeffs_zero_of_four_eqs {α α' b c b' c' A B C D : K} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hbc : b ≠ c) (hbc' : b' ≠ c') (h₁ : A * α * α' + B * α + C * α' + D = 0)
    (h₂ : A * α * α' * b' + B * α * c' + C * α' * b' + D * c' = 0)
    (h₃ : A * α * α' * b + B * α * b + C * α' * c + D * c = 0)
    (h₄ : A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c' = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hcb := sub_ne_zero.2 hbc.symm
  have hConjDiffNeZero := sub_ne_zero.2 hbc'.symm
  have hA : A * (α * α' * (c - b) * (c' - b')) = 0 := by
    linear_combination (c * c') * h₁ - c * h₂ - c' * h₃ + h₄
  have hB : B * (α * (c - b) * (b' - c')) = 0 := by
    linear_combination (c * b') * h₁ - c * h₂ - b' * h₃ + h₄
  have hC : C * (α' * (b - c) * (c' - b')) = 0 := by
    linear_combination (b * c') * h₁ - b * h₂ - c' * h₃ + h₄
  have hD : D * ((b - c) * (b' - c')) = 0 := by
    linear_combination (b * b') * h₁ - b * h₂ - b' * h₃ + h₄
  have hbcSubNe := sub_ne_zero.2 hbc
  have hbcPrimeSubNe := sub_ne_zero.2 hbc'
  refine ⟨(mul_eq_zero.1 hA).resolve_right ?_, (mul_eq_zero.1 hB).resolve_right ?_,
    (mul_eq_zero.1 hC).resolve_right ?_, (mul_eq_zero.1 hD).resolve_right ?_⟩ <;>
    simp [*]

private lemma bilinear_bound_image [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} {n : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : BoundedBilinearIntersections σ S n) :
    BoundedBilinearIntersections σ (crossRatio2 a b c '' (S \ {c})) n := by
  intro A B C D hABCD
  obtain ⟨α, hα⟩ : ∃ α, α = (a - c) / (a - b) := ⟨_, rfl⟩
  have hα₀ : α ≠ 0 := hα ▸ div_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hab)
  have hφ (z : K) : crossRatio2 a b c z = α * (z - b) / (z - c) := by
    rw [hα, crossRatio2, div_mul_eq_mul_div, div_div]
  have hMapFraction (z : K) : σ (crossRatio2 a b c z) = σ α * (σ z - σ b) / (σ z - σ c) := by
    rw [hφ, map_div₀, map_mul, map_sub, map_sub]
  refine le_trans ?_ (hS (A * α * σ α + B * α + C * σ α + D)
    (-(A * α * σ α * σ b + B * α * σ c + C * σ α * σ b + D * σ c))
    (-(A * α * σ α * b + B * α * b + C * σ α * c + D * c))
    (A * α * σ α * b * σ b + B * α * b * σ c + C * σ α * c * σ b + D * c * σ c) ?_)
  · refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (crossRatio2 a b c) _)
    rintro _ ⟨⟨z, ⟨hzMem42, hz⟩, rfl⟩, hy⟩
    refine ⟨z, ⟨hzMem42, ?_⟩, rfl⟩
    rw [← bilinear_cross_ratio_expand (hφ z) (hMapFraction z) hz (σ.injective.ne hz), hy, mul_zero]
  · intro h₀
    simp only [Prod.mk.injEq, neg_eq_zero] at h₀
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ := coeffs_zero_of_four_eqs hα₀ ((map_ne_zero σ).2 hα₀) hbc
      (σ.injective.ne hbc) h₁ h₂ h₃ h₄
    exact hABCD rfl

theorem cross_ratio_transform_properties : CrossRatioMapProperties := by
  intro K _ _ σ S a b c hab hac hbc
  exact ⟨cross_ratio_injOn hab hac hbc,
    fun _ _ _ _ ha' hb' hc' hz => cross_ratio_comp hab hac hbc ha' hb' hc' hz,
    fun ha hb hc hS => square_differences_image σ hab hS ha hb hc,
    fun _ h => bilinear_bound_image σ hab hac hbc h⟩

end ArithmeticResults.HyperellipticHeights
