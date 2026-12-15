/- Reading edition
Shows points with rational squared distances to 0, 1 and a nonreal point lie in ℚ+ℚ·i·Im
w0, and deduces such sets admit a rational scaling property.
-/

module
public import P.Consequences.P.PolynomialValuesAndRationalDistanceReductions

public section

noncomputable section

namespace ArithmeticResults

open Complex

private lemma re_eq_of_normSq_rat {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) : u.re = ((1 + q₁ - q₂) / 2 : ℚ) := by
  rw [normSq_apply] at h₁ h₂
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h₂
  push_cast
  linarith

private lemma im_sq_eq_of_normSq_rat {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) :
    u.im ^ 2 = ((q₁ - ((1 + q₁ - q₂) / 2) ^ 2 : ℚ) : ℝ) := by
  have hTailBound := re_eq_of_normSq_rat h₁ h₂
  rw [normSq_apply] at h₁
  push_cast at hTailBound ⊢
  linear_combination h₁ - (u.re + (1 + q₁ - q₂) / 2) * hTailBound

private lemma eq_rat_combination_of_rat_distances {T : Set ℂ}
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∃ q : ℚ, normSq (u - v) = q) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    {w₀ : ℂ} (hw₀ : w₀ ∈ T) (hMapAux4 : w₀.im ≠ 0) {u : ℂ} (hu : u ∈ T) :
    ∃ s t : ℚ, u = s + t * (w₀.im * I) := by
  obtain ⟨q₁, hq₁⟩ := hT u hu 0 h0
  obtain ⟨q₂, hq₂⟩ := hT u hu 1 h1
  obtain ⟨q₃, hThirdAux⟩ := hT w₀ hw₀ 0 h0
  obtain ⟨intersectionTerm, haFourDvd⟩ := hT w₀ hw₀ 1 h1
  obtain ⟨distSq, hDistSq3⟩ := hT u hu w₀ hw₀
  rw [sub_zero] at hq₁ hThirdAux
  have hReEq6 := re_eq_of_normSq_rat hq₁ hq₂
  have hReEqAux := re_eq_of_normSq_rat hThirdAux haFourDvd
  have hsq := im_sq_eq_of_normSq_rat hThirdAux haFourDvd
  set s : ℚ := (1 + q₁ - q₂) / 2
  set s₀ : ℚ := (1 + q₃ - intersectionTerm) / 2
  have hProdBound : (((q₁ + q₃ - distSq) / 2 - s * s₀ : ℚ) : ℝ) = u.im * w₀.im := by
    rw [normSq_apply] at hq₁ hThirdAux hDistSq3
    simp only [sub_re, sub_im] at hDistSq3
    push_cast
    rw [← hReEq6, ← hReEqAux]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((q₁ + q₃ - distSq) / 2 - s * s₀) / (q₃ - s₀ ^ 2) :=
    ⟨_, rfl⟩
  have ht' : (t : ℝ) * w₀.im = u.im := by
    rw [ht, Rat.cast_div, ← hsq, hProdBound]
    field_simp
  refine ⟨s, t, Complex.ext ?_ ?_⟩
  · simp [hReEq6]
  · simpa using ht'.symm

theorem rational_distance_set_scaled : NormalizedRationalDistanceCoordinates := by
  rintro S hS h0 h1 ⟨w, hw, hMapAux4⟩
  have hT : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, normSq (u - v) = q := by
    intro u hu v hWitness
    obtain ⟨t, ht⟩ := hS u hu v hWitness
    exact ⟨t ^ 2, by rw [normSq_eq_norm_sq, ht]; push_cast; rfl⟩
  obtain ⟨q₃, hThirdAux⟩ := hT w hw 0 h0
  obtain ⟨intersectionTerm, haFourDvd⟩ := hT w hw 1 h1
  rw [sub_zero] at hThirdAux
  set k : ℚ := q₃ - ((1 + q₃ - intersectionTerm) / 2) ^ 2
  have hsq : w.im ^ 2 = k := im_sq_eq_of_normSq_rat hThirdAux haFourDvd
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hsq ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hMapAux4).symm
    exact_mod_cast this
  have habs : |w.im| = √k := by rw [← Real.sqrt_sq_eq_abs, hsq]
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, w.im = ε * √k := by
    rcases abs_choice w.im with h | h
    · exact ⟨1, by rw [← habs, h]; simp⟩
    · exact ⟨-1, by rw [← habs, h]; simp⟩
  refine ⟨k, hk, fun z hz ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := eq_rat_combination_of_rat_distances hT h0 h1 hw hMapAux4 hz
  exact ⟨s, t * ε, by rw [hst, hε]; push_cast; ring⟩

end ArithmeticResults
