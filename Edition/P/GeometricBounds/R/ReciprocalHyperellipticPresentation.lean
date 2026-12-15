/- Reading edition
Shows polynomial reversal preserves separability and uses a trailing degree bound to
construct the reciprocal hyperelliptic presentation with positive polynomial degree.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace reciprocal_presentation

variable {k : Type} [Field k]

theorem squarefree_mirror {G : k[X]} (hG : Squarefree G) : Squarefree G.mirror := by
  intro q hq
  have hGNe : G ≠ 0 := hG.ne_zero
  obtain ⟨s, hs⟩ := hq
  have h2 : q.mirror * q.mirror ∣ G := by
    refine ⟨s.mirror, ?_⟩
    rw [← mirror_mul_of_domain, ← mirror_mul_of_domain, ← hs, mirror_mirror]
  have hu := hG _ h2
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    apply hGNe
    rw [← mirror_mirror (p := G), hs]
    simp
  have hd : q.natDegree = 0 := by
    rw [← mirror_natDegree]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hd]
  refine isUnit_C.mpr (Ne.isUnit ?_)
  intro h0
  apply hQNeZero
  rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]

theorem separable_reverse {G : k[X]} (hG : G.Separable) : G.reverse.Separable := by
  let φ := algebraMap k (AlgebraicClosure k)
  have hm : (G.map φ).Separable := hG.map
  have hsq : Squarefree (G.map φ).mirror := squarefree_mirror hm.squarefree
  have hsep : (G.map φ).mirror.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hRevSep : (G.map φ).reverse.Separable :=
    hsep.of_dvd ⟨X ^ (G.map φ).natTrailingDegree, rfl⟩
  have he : (G.map φ).reverse = G.reverse.map φ := by
    rw [reverse, reverse, natDegree_map, reflect_map]
  rw [he] at hRevSep
  exact (separable_map φ).mp hRevSep

theorem natTrailingDegree_le_one_of_separable {G : k[X]} (hG : G.Separable) : G.natTrailingDegree ≤ 1 := by
  by_contra h
  replace h := not_le.mp h
  have hX : X ^ 2 ∣ G := X_pow_dvd_iff.mpr fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd h)
  rw [pow_two] at hX
  exact not_isUnit_X (hG.squarefree X hX)

end reciprocal_presentation

theorem reciprocal_presentation : ReciprocalPresentation := by
  intro k K _ _ _ g G hG
  obtain ⟨_, hsep, hNatDeg, _⟩ := hG
  have hR : reflect (2 * g + 2) G = G.reverse := by rw [reverse, hNatDeg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; exact reciprocal_presentation.separable_reverse hsep
  · rw [hR, reverse_natDegree, hNatDeg]
    have := reciprocal_presentation.natTrailingDegree_le_one_of_separable hsep
    omega
  · intro x y ⟨hxMem, hy, hadj⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hxMem (isAlgebraic_zero)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hxMem (IsAlgebraic.inv_iff.mp h)
    · let _ : Invertible x := invertibleOfNonzero hx0
      have key := eval₂_reflect_mul_pow (algebraMap k K) x (2 * g + 2) G hNatDeg.le
      rw [invOf_eq_inv] at key
      rw [aeval_def, div_pow, ← pow_mul, hy, aeval_def, ← key]
      rw [show (g + 1) * 2 = 2 * g + 2 by ring]
      field_simp
    · rw [eq_top_iff, ← hadj]
      rw [adjoin_le_iff]
      intro z hz
      rcases hz with h | h <;> rw [h]
      · have : x⁻¹ ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} := subset_adjoin k _ (by simp)
        simpa using inv_mem this
      · have h1 : y / x ^ (g + 1) ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} :=
          subset_adjoin k _ (by simp)
        have h2 : x⁻¹ ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} := subset_adjoin k _ (by simp)
        have h3 := mul_mem h1 (pow_mem (inv_mem h2) (g + 1))
        rw [inv_inv, div_mul_cancel₀ _ (pow_ne_zero _ hx0)] at h3
        exact h3

end ArithmeticCore.MilnorWood2.Algebra3
