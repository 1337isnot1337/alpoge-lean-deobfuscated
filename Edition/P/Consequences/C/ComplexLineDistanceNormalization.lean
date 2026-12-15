/- Reading edition
Maps two distinct points of a complex line to zero and one, tracks rational distance
bounds in both directions, and transfers the normalized line estimate.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open StatementData ArithmeticCore.V.Vojta AuxiliaryLemmas

private theorem mem_line_iff_normalized_im_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {O U : ℂ}
    (hO : O ∈ complexLine a b c) (hU : U ∈ complexLine a b c) (hBlockU : O ≠ U) (z : ℂ) :
    z ∈ complexLine a b c ↔ ((z - O) / (U - O)).im = 0 := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 hBlockU.symm
  simp only [complexLine, Set.mem_ofPred_eq] at hO hU ⊢
  rw [Complex.div_im, ← sub_div, div_eq_zero_iff, or_iff_left (Complex.normSq_pos.2 hd).ne']
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · intro hz
    rcases hab with ha | hb
    · refine mul_left_cancel₀ ha ?_
      linear_combination (z.im - O.im) * (hU - hO) - (U.im - O.im) * (hz - hO)
    · refine mul_left_cancel₀ hb ?_
      linear_combination (U.re - O.re) * (hz - hO) - (z.re - O.re) * (hU - hO)
  · intro h
    have hTailBound : U.re - O.re ≠ 0 ∨ U.im - O.im ≠ 0 := by
      by_contra! h'
      exact hd (Complex.ext (by simpa using h'.1) (by simpa using h'.2))
    rcases hTailBound with hTailBound | hMapAux4
    · refine mul_left_cancel₀ hTailBound ?_
      linear_combination (z.re - O.re) * (hU - hO) + b * h + (U.re - O.re) * hO
    · refine mul_left_cancel₀ hMapAux4 ?_
      linear_combination (z.im - O.im) * (hU - hO) - a * h + (U.im - O.im) * hO

private theorem dist_normalize_eq_div (O U z w : ℂ) :
    dist ((z - O) / (U - O)) ((w - O) / (U - O)) = dist z w / dist U O := by
  rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq, div_sub_div_same,
    sub_sub_sub_cancel_right, norm_div]

private theorem rational_distances_normalize {S : Set ℂ} (hS : HasRationalComplexDistances S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    HasRationalComplexDistances ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem bounded_dist_normalize {g g' : ℕ} {O U z w : ℂ} (hzw : BoundedRationalDistance g z w)
    (hBlockU : BoundedRationalDistance g' O U) :
    BoundedRationalDistance (g * g') ((z - O) / (U - O)) ((w - O) / (U - O)) := by
  obtain ⟨s, hs, hs'⟩ := hzw
  obtain ⟨r, hr, hr'⟩ := hBlockU
  exact ⟨s / r, hs.div3 hr, by rw [dist_normalize_eq_div, hs', dist_comm, hr', Rat.cast_div]⟩

private theorem bounded_dist_of_normalize {b g' : ℕ} {O U z w : ℂ} (hBlockU : O ≠ U)
    (h : BoundedRationalDistance b ((z - O) / (U - O)) ((w - O) / (U - O))) (hr : BoundedRationalDistance g' O U) :
    BoundedRationalDistance (g' * b) z w := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨r, hr, hr'⟩ := hr
  have hr0 : (r : ℝ) ≠ 0 := hr' ▸ dist_ne_zero.2 hBlockU
  rw [dist_normalize_eq_div, dist_comm U O, hr'] at hs'
  refine ⟨r * s, hr.mul hs, ?_⟩
  rw [Rat.cast_mul, ← hs', mul_div_cancel₀ _ hr0]

theorem derive_complex_line_bound : LineBoundFromRealAxis := by
  intro G G' hGG' hProj7 g S hS a b c hab u w hu hw hwAux4 hwu
  rintro z ⟨hzLeS, hLevel⟩ i
  obtain ⟨hinj, hScaleBound7, hud⟩ := hu
  have hBlockU : u 0 ≠ u 1 := fun h ↦ absurd (hinj h) (by decide)
  have hd : u 1 - u 0 ≠ 0 := sub_ne_zero.2 hBlockU.symm
  set φ : ℂ → ℂ := fun z ↦ (z - u 0) / (u 1 - u 0) with hφ
  have hPhiInj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  have hL := mem_line_iff_normalized_im_zero hab (hScaleBound7 0).2 (hScaleBound7 1).2 hBlockU
  have hr : BoundedRationalDistance g (u 0) (u 1) := hud 0 1
  have h0 : φ (u 0) = 0 := by simp [hφ]
  have h1 : φ (u 1) = 1 := div_self hd
  have hwj (j : Fin 5) (k : Fin 2) : BoundedRationalDistance (g * g) (φ (w j)) (φ (u k)) :=
    bounded_dist_normalize (hwu _ ⟨j, rfl⟩ k) hr
  have key := hProj7 (g * g) (φ '' S)
    (rational_distances_normalize hS (hScaleBound7 0).1 (hScaleBound7 1).1) ⟨u 0, (hScaleBound7 0).1, h0⟩
    ⟨u 1, (hScaleBound7 1).1, h1⟩ (φ ∘ w) (hPhiInj.comp hw)
    (fun j ↦ ⟨⟨w j, (hwAux4 j).1, rfl⟩, fun h ↦ (hwAux4 j).2 ((hL _).2 h), h0 ▸ hwj j 0, h1 ▸ hwj j 1⟩)
    (φ z) ⟨z, hzLeS, rfl⟩ ((hL z).1 hLevel)
  have hb : g * G (g * g) ≤ G' g := by
    have h := hGG'.1
    refine hGG'.le (i := 3) ?_ (by norm_num)
    exact h.val_prod_le_add (h.le_growth_iterate 2 g)
      (h.growth_le_step (h.up (h.val_prod_le_add (h.le_growth_iterate 0 g) (h.le_growth_iterate 0 g)) (by norm_num)))
  fin_cases i
  · exact (bounded_dist_of_normalize hBlockU (h0 ▸ key.1 : BoundedRationalDistance _ (φ z) (φ (u 0))) hr).mono hb
  · exact (bounded_dist_of_normalize hBlockU (h1 ▸ key.2 : BoundedRationalDistance _ (φ z) (φ (u 1))) hr).mono hb

end ArithmeticResults.HomogeneousMap
