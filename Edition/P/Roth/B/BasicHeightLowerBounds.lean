/- Reading edition
Shows relativeMultiplicativeHeight x is at least one when a coordinate of x equals one. It also proves formHeight2 is nonnegative, the logarithm of the absolute discriminant is nonnegative, and intSupNorm is at least one for a nonzero integer vector. These bounds are bundled in height_basic_bounds. Warning: one_le_relative_log_height_of_apply_eq_one bounds relativeMultiplicativeHeight, not a logarithmic height. Warning: one_le_intHeight_of_ne_zero bounds intSupNorm, not a separate integer height.
-/

module
public import P.Roth.L.LinearFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem one_le_relative_log_height_of_apply_eq_one {n : ℕ} (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ =
    1) : 1 ≤ relativeMultiplicativeHeight x := by
  unfold relativeMultiplicativeHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm2 w x := fun w => by
    unfold infiniteNorm2
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) i₀ (by rw [h1, map_one])
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm2 v x := fun v => by
    unfold finiteNorm2
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) i₀ (by rw [h1, map_one])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

theorem form_height_nonneg {n : ℕ} (α : Fin n → K) : 0 ≤ formHeight2 α := by
  unfold formHeight2 absoluteLogProjectiveHeight
  exact div_nonneg (Real.log_nonneg (one_le_relative_log_height_of_apply_eq_one _ 0 (by simp))) (Nat.cast_nonneg _)

theorem log_abs_discr_nonneg30 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem one_le_intHeight_of_ne_zero {n : ℕ} (x : Fin n → ℤ) (hx : x ≠ 0) : 1 ≤ intSupNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have h : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    rw [← Int.cast_abs]
    exact_mod_cast h
  unfold intSupNorm
  exact le_ciSup_of_le (Finite.bddAbove_range fun i => |(x i : ℝ)|) i h1

theorem height_basic_bounds : FormHeightAndSupNormLowerBounds :=
  ⟨fun F _ _ _ α => ⟨form_height_nonneg α, by
      unfold formHeightWithDiscriminant
      linarith [log_abs_discr_nonneg30 (K := F)]⟩,
    fun _ x hx => one_le_intHeight_of_ne_zero x hx⟩

end ArithmeticCore.Roth2.Subspace2
