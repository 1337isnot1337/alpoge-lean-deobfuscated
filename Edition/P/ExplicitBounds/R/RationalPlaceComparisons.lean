/- Reading edition
Proves elements bounded by one at every finite place are integral, and compares finite
place values of rationals with powers of p-adic norms to transfer bounds.
-/

import P.ExplicitBounds.M.MinimalVectorDefinitions
import Mathlib.NumberTheory.Padics.PadicNorm

section

noncomputable section
namespace ArithBounds.FieldCounting.PlaceIntegrality
open NumberField Polynomial

section NumberFields2
variable {F : Type} [Field F] [NumberField F]

theorem finite_place_le_one_of_is_integral3 {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem isIntegral_of_place_le_one {x : F} (h : ∀ w : FinitePlace F, w x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation F x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

variable {w : FinitePlace F} {p n : ℕ}

theorem place_rat_le_one (hValEq14 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {t : ℚ}
    (ht : padicNorm p t ≤ 1) : w (t : F) ≤ 1 := by
  rw [hValEq14]
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg t) (by exact_mod_cast ht)

theorem place_rat_lt_one (hValEq14 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n)
    (hn : n ≠ 0) {t : ℚ}
    (ht : padicNorm p t < 1) : w (t : F) < 1 := by
  rw [hValEq14]
  exact pow_lt_one₀ (by exact_mod_cast padicNorm.nonneg t) (by exact_mod_cast ht) hn

end NumberFields2

end ArithBounds.FieldCounting.PlaceIntegrality
