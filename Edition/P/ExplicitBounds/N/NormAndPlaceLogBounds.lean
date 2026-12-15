/- Reading edition
Bounds the absolute norm of an algebraic integer by one place times a power of its house,
then derives logarithmic norm bounds and lower bounds at each infinite place.
-/

import P.ExplicitBounds.N.NumberFieldExplicitArithmeticBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open _root_.NumberField ArithmeticCore

theorem abs_norm_le_place_mul_house_pow {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (w :
    InfinitePlace F) :
    |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
  have h := norm_norm_le_norm_mul_house_pow (x : F) w.embedding
  rw [InfinitePlace.norm_embedding_eq, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Algebra.coe_norm_int] at h
  simpa using h

theorem infinite_place_le_house {F : Type} [Field F] [NumberField F] (x : F) (w : InfinitePlace F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem norm_and_place_log_bounds : NormAndPlaceLowerBounds := by
  intro d F _ _ hd x
  have hOneLeD : 1 ≤ d := hd ▸ Module.finrank_pos
  set H := max 1 (house (x : F)) with hH
  have hOneLeH : 1 ≤ H := le_max_left _ _
  have hHouseLeH : house (x : F) ≤ H := le_max_right _ _
  have hHPos : 0 < H := lt_of_lt_of_le one_pos hOneLeH
  have hlh : HeightElimination.logHouse x = Real.log H := rfl
  have key : ∀ w : InfinitePlace F, |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * H ^ (d - 1) := by
    intro w
    refine (abs_norm_le_place_mul_house_pow x w).trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) hHouseLeH _) (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hN : |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := by
      refine (key w).trans ?_
      have hw : w (x : F) ≤ H := (infinite_place_le_house _ w).trans hHouseLeH
      calc w (x : F) * H ^ (d - 1) ≤ H * H ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = H ^ d := by rw [← pow_succ']; congr 1; omega
    have hmax : max 1 |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := max_le (one_le_pow₀ hOneLeH) hN
    unfold ArithmeticCore.integerLogHeight
    rw [hlh, ← Real.log_pow]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  · intro hx w
    have hN1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      have hNormNeZero : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
      exact_mod_cast Int.one_le_abs hNormNeZero
    have hw0 : 0 < w (x : F) := by
      rw [InfinitePlace.pos_iff]
      exact_mod_cast hx
    have h1 : 1 ≤ w (x : F) * H ^ (d - 1) := hN1.trans (key w)
    have hLogSumNonneg : 0 ≤ Real.log (w (x : F)) + ((d - 1 : ℕ) : ℝ) * Real.log H := by
      rw [← Real.log_pow, ← Real.log_mul hw0.ne' (by positivity)]
      exact Real.log_nonneg h1
    rw [hlh]
    have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hOneLeD, Nat.cast_one]
    rw [hc] at hLogSumNonneg
    linarith

end ArithBounds.SubspaceTheorem2
