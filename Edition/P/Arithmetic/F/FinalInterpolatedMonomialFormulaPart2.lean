/- Reading edition
Regroups products over complementary index sets to express the last interpolated product
as a monomial with explicit exponents for each copied variable.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatementsPart3

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

theorem prod_erase_pow_eq_prod_pow_sum_erase {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i =
      ∏ j, f j ^ (∑ i ∈ Finset.univ.erase j, g i) := by
  simp_rw [← Finset.prod_pow]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have e : ∀ a : ι, Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) := fun a => by
    ext b; simp
  simp_rw [e, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem final_interpolated_product_formula : finalInterpolatedProductFormula := by
  intro K _ d r κ δ h
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by have := i.isLt; omega
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  unfold stageProduct2
  rw [h0, h1, Finset.prod_empty, one_mul]
  unfold auxiliaryMonomial finalCExponent finalMExponent
  simp_rw [Finset.prod_mul_distrib, pow_add, Finset.prod_mul_distrib]
  rw [prod_erase_pow_eq_prod_pow_sum_erase (fun i => (X (AuxVar2.c, i) : MvPolynomial (AuxVar2 r × Fin d) K)) (interpolationExponent d κ)]
  ring

end ArithmeticCore.A
