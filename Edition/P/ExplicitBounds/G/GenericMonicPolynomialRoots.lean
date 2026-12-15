/- Reading edition
Defines the generic monic polynomial with indeterminate coefficients, bounds its
coefficients, shows specialisation at elementary symmetric values gives ∏(X − z_a), and
proves the generic root bound statement.
-/

import P.Vojta.R.RootVariationAndRigidityEstimates
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation
open MvPolynomial ArithmeticCore.V.Vojta

namespace genericRootBound

def genericMonicPolynomial {d : ℕ} {τ : Type} (u : Fin d → τ) : Polynomial (MvPolynomial τ ℤ) :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (X (u i)) * Polynomial.X ^ (i : ℕ)

theorem bounded_generic_coeff {d : ℕ} {τ : Type} (u : Fin d → τ) (k : ℕ) :
    Bounded2 (d + 2) ((genericMonicPolynomial u).coeff k) := by
  have h₁ : Bounded2 (d + 1) ((Polynomial.X ^ d : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g := 1) (by omega)
        (by simpa using DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le (σ := τ) (g := 1) (m := 1)
              (by norm_num))
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero _
  have h₂ : Bounded2 (d + 1)
      ((∑ i : Fin d, Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k) := by
    rw [Polynomial.finsetSum_coeff]
    have h := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum (g := 1) Finset.univ
      (fun i : Fin d => (Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k)
      (fun i _ => by
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _
        · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero _)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at h
    exact h
  rw [genericMonicPolynomial, Polynomial.coeff_add]
  exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
      (by omega) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_add2 h₁ h₂)

theorem generic_map_eq_prod {d : ℕ} {τ A : Type} [CommRing A] [Nontrivial A] (u : Fin d → τ)
    (z : Fin d → A) (y : τ → A)
    (hy : y ∘ u = Interpolation.constraintCoeffs z) :
    (genericMonicPolynomial u).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom =
      ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  set P : Polynomial A := ∏ a, (Polynomial.X - Polynomial.C (z a)) with hP
  have hMonic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _
      => Polynomial.monic_X_sub_C (z a)
  have hIndexWeightEq : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp
  conv_rhs => rw [hMonic.as_sum, hIndexWeightEq, ← Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) d]
  rw [genericMonicPolynomial, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have := congrFun hy i
  simp only [Function.comp_apply] at this
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, this, Interpolation.constraintCoeffs, hP]

theorem eval_optionEquivLeft_map {τ A : Type} [CommRing A] (x : A) (y : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    ((optionEquivLeft ℤ τ H).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom).eval x =
      aeval (fun o : Option τ => o.elim x y) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

end genericRootBound

open genericRootBound in
theorem generic_root_bound_holds : Interpolation.genericRootBound := by
  intro _ g d τ u H hH
  classical
  have hh : UnivariateCoefficientBound g (optionEquivLeft ℤ τ H) :=
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.univariate_coeff_bound_of_bounded hH
  refine ⟨Polynomial.resultant (genericMonicPolynomial u) (optionEquivLeft ℤ τ H) d g, ?_, ?_⟩
  · have hM : ∀ i j, Bounded2 (d + g + 2)
      (Polynomial.sylvester (genericMonicPolynomial u) (optionEquivLeft ℤ τ H) d g i j) := by
      intro i j
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega) (hh.2 _)
        · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero _
      | right j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega) (bounded_generic_coeff u _)
        · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero _
    have hCardBound := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_det _ hM
    rw [Fintype.card_fin] at hCardBound
    refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 ?_ hCardBound
    nlinarith
  · intro A _ z y hy
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    set φ : MvPolynomial τ ℤ →+* A := (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom with hφ
    have hle : ((optionEquivLeft ℤ τ H).map φ).natDegree ≤ g :=
        Polynomial.natDegree_map_le.trans hh.1
    have hIndexWeightEq : (∏ a, (Polynomial.X - Polynomial.C (z a))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
      simp
    have hResultantProd := Polynomial.resultant_prod_left Finset.univ
        (fun a => Polynomial.X - Polynomial.C (z a))
      ((optionEquivLeft ℤ τ H).map φ) g (by simp) hle
    rw [hIndexWeightEq] at hResultantProd
    calc aeval y (Polynomial.resultant (genericMonicPolynomial u) (optionEquivLeft ℤ τ H) d g)
        = φ (Polynomial.resultant (genericMonicPolynomial u) (optionEquivLeft ℤ τ H) d g) := rfl
      _ = Polynomial.resultant ((genericMonicPolynomial u).map φ) ((optionEquivLeft ℤ τ H).map φ) d g :=
          (Polynomial.resultant_map_map _ _ _ _ φ).symm
      _ = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H := by
          rw [hφ, generic_map_eq_prod u z y hy, ← hφ, hResultantProd]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hle, hφ,
            eval_optionEquivLeft_map]

end ArithBounds.CountingFieldsBounds2.Interpolation
