/- Reading edition
Shows that adjoining a polynomial outside a prime ideal whose quotient has Krull dimension
at most two leaves dimension at most one.
-/

module
public import P.Arithmetic.K.KrullDimensionOfPolynomialQuotients
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.CellDecomposition

private theorem le_one_of_add_one_le_two {d : WithBot ℕ∞} (h : d + 1 ≤ 2) : d ≤ 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe k =>
      have h' : (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by simpa using h
      rw [WithBot.coe_le_coe, Nat.cast_le] at h'
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast (by omega : k ≤ 1))

theorem dimension_le_one_of_adjoin_equation : hypersurfaceSectionDimDrop := by
  intro m I H hI hdim hH
  have hle : I ≤ I ⊔ Ideal.span {H} := le_sup_left
  refine le_one_of_add_one_le_two (le_trans ?_ hdim)
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    (r := Ideal.Quotient.mk I H) ?_ ?_
  · refine mem_nonZeroDivisors_of_ne_zero ?_
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self H)

end ArithmeticCore.IntegralPointCounting2.CellDecomposition
