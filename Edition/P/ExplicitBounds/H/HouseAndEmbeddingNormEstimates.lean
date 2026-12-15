/- Reading edition
Relates the house of a number field element to its infinite places and expresses the
absolute norm of an algebraic integer as a product over embeddings.
-/

import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm

section

namespace ArithBounds.NumberFieldBounds

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem house_le_of_embedding_bounds (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h

theorem house_le_of_infinitePlace_bounds (x : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B :=
  NumberFieldBounds.house_le_of_embedding_bounds x hB fun φ => by
    simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x :=
  w.norm_embedding_eq x ▸ norm_embedding_le_house x w.embedding

theorem card_complex_embeddings_eq_finrank : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F :=
  AlgHom.card ℚ F ℂ

theorem one_le_abs_norm_of_ne_zero {x : 𝓞 F} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
  mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

theorem prod_embedding_norm_eq_abs_norm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), ← Algebra.coe_norm_int x]
  simp

end ArithBounds.NumberFieldBounds
