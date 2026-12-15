/- Reading edition
Finds a common positive denominator valid under all number field embeddings and bounds its
summed negative logarithms over finite places.
-/

module
public import P.Consequences.N.NumberFieldPlaceEstimates
public import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalCodimensionTwoReduction
open NumberField Module

theorem exists_uniform_common_denominator {k : Type} [Field k] [NumberField k] (S : Finset k) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (χ : k →+* F) (w : FinitePlace F), ∀ c ∈ S,
      w ((R : F) * χ c) ≤ 1 := by
  classical
  choose d hd hint using fun c : k => SimultaneousNonintegrality.exists_pos_integral_multiple c
  refine ⟨∏ c ∈ S, d c, Finset.prod_pos fun c _ => hd c, fun F _ _ χ w c hc => ?_⟩
  have hk : IsIntegral ℤ (((∏ c ∈ S, d c : ℕ) : k) * c) := by
    rw [← Finset.mul_prod_erase S d hc, Nat.cast_mul, mul_comm ((d c : ℕ) : k), mul_assoc]
    exact (isIntegral_natCast _).mul (hint c)
  have hF : IsIntegral ℤ ((((∏ c ∈ S, d c : ℕ)) : F) * χ c) := by
    simpa using hk.map χ.toIntAlgHom
  exact SimultaneousNonintegrality.finite_place_le_one_of_is_integral5 w hF

theorem finite_place_nat_cast_le_one6 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (R : ℕ) :
    w (R : F) ≤ 1 :=
  SimultaneousNonintegrality.finite_place_le_one_of_is_integral5 w (isIntegral_natCast R)

theorem sum_neg_log_finite_place_nat_cast_le2 {F : Type} [Field F] [NumberField F] (R : ℕ) (hR : 0 < R) (T : Finset (FinitePlace F)) :
    ∑ w ∈ T, -Real.log (w (R : F)) ≤ finrank ℚ F * Real.log R := by
  classical
  have hx : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hfin := FinitePlace.hasFiniteMulSupport hx
  set U := hfin.toFinset ∪ T
  have hpos : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.mpr hx
  have hT : ∑ w ∈ T, -Real.log (w (R : F)) ≤ ∑ w ∈ U, -Real.log (w (R : F)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ =>
      neg_nonneg.mpr (Real.log_nonpos (hpos w).le (finite_place_nat_cast_le_one6 w R))
  have hFinprodEq : ∏ᶠ w : FinitePlace F, w (R : F) = ∏ w ∈ U, w (R : F) :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => Finset.mem_union_left _ (hfin.mem_toFinset.mpr hw)
  have hnorm : ∏ w ∈ U, w (R : F) = ((R : ℝ) ^ finrank ℚ F)⁻¹ := by
    rw [← hFinprodEq, FinitePlace.prod_eq_inv_abs_norm hx]
    have : (R : F) = algebraMap ℚ F (R : ℚ) := by simp
    rw [this, Algebra.norm_algebraMap]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  have hLogSum : ∑ w ∈ U, -Real.log (w (R : F)) = finrank ℚ F * Real.log R := by
    rw [Finset.sum_neg_distrib, ← Real.log_prod fun w _ => (hpos w).ne', hnorm, Real.log_inv, neg_neg,
      Real.log_pow]
  exact hT.trans hLogSum.le

end ArithmeticResults.LogCotangent2.LocalCodimensionTwoReduction
