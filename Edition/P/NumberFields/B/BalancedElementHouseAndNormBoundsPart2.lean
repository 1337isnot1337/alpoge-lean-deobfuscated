/- Reading edition
Uses the product formula for the absolute norm to derive house and logarithmic norm bounds
from uniform bounds at infinite places.
-/

import P.NumberFields.B.BalancedFactorizationStatementsPart3

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open NumberField

private lemma house_le_of_forall_embedding_norm_le {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma abs_int_norm_eq_prod_places {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma abs_norm_bounds_of_balanced {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) (hc : 1 ≤ balanceConstant F * c)
    (hx : IsBalancedAt x c) :
    (balanceConstant F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * balanceConstant F * c) ^ Module.finrank ℚ F := by
  rw [abs_int_norm_eq_prod_places, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem balanced_element_bounds : BalancedElementBounds := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * balanceConstant F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * balanceConstant F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have hHouseLe : house (x : F) ≤ 3 * balanceConstant F * c := house_le_of_forall_embedding_norm_le _ hB hconj
  obtain ⟨hlo, hhi⟩ := abs_norm_bounds_of_balanced x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have hLogNormEq : ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [ArithmeticCore.integerLogHeight, max_eq_right hN1]
  refine ⟨fun φ => ?_, hHouseLe, ?_, ?_⟩
  · refine hHouseLe.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [ArithmeticCore.NumberFields.logNorm2, hLogNormEq, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [ArithmeticCore.NumberFields.logNorm2, hLogNormEq, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
