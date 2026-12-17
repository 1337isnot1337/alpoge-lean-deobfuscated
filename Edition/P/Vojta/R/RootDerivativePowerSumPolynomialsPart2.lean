/- Reading edition
For each `N` and exponent `E`, constructs an integer polynomial `τ` such that, for every tuple `ε` in a commutative ring, evaluating `τ` at the coefficients below degree `N` of `∏ i, (X - C (ε i))` gives `∑ i, lossWeight ε i ^ E`. The proof uses permutation symmetry and the fundamental theorem for symmetric polynomials. Warning: `lossWeight` is the imported root derivative weight; no loss quantity occurs in this file.
-/

module
public import P.Vojta.U.UnramifiedPeriodReductionFrameworkPart2
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation.rootDerivativePowerSumExistence
open Polynomial

theorem map_root_derivative_weight {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A) (i : Fin N) :
    f (lossWeight ε i) = lossWeight (fun j => f (ε j)) i := by
  have hg : (∏ j, (X - C (ε j))).map f = ∏ j, (X - C (f (ε j))) := by
    simp [Polynomial.map_prod]
  simp only [lossWeight, map_mul, ← hg, derivative_map, eval_map, eval₂_hom]

theorem map_coeff_prod_X_sub_C {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A)
    (j : ℕ) : f ((∏ i, (X - C (ε i))).coeff j) = (∏ i, (X - C (f (ε i)))).coeff j := by
  rw [← coeff_map]
  simp [Polynomial.map_prod]

theorem root_derivative_weight_perm {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    lossWeight (fun j => ε (σ j)) i = lossWeight ε (σ i) := by
  have h : ∏ j, (X - C (ε (σ j))) = ∏ j, (X - C (ε j)) := Equiv.prod_comp σ fun j => X - C (ε j)
  simp only [lossWeight, h]

theorem coeff_prod_x_sub_c_eq_signed_esymm {N : ℕ} (j : ℕ) (hj : j ≤ N) :
    (∏ i : Fin N, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j =
      (-1) ^ (N - j) * MvPolynomial.esymm (Fin N) ℤ (N - j) := by
  have h := Multiset.prod_X_sub_C_coeff
    (Finset.univ.val.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)) (k := j) (by simpa using hj)
  simp only [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  rw [MvPolynomial.esymm_eq_multiset_esymm, ← h]
  rfl

end ArithmeticCore.V.PeriodRepresentation.rootDerivativePowerSumExistence

namespace ArithmeticCore.V.PeriodRepresentation
open Polynomial rootDerivativePowerSumExistence

theorem exists_root_derivative_power_sum : rootDerivativePowerSumExistence := by
  intro N E
  let P : MvPolynomial (Fin N) ℤ := ∑ i, lossWeight MvPolynomial.X i ^ E
  have hsymm : P ∈ MvPolynomial.symmetricSubalgebra (Fin N) ℤ := by
    rw [MvPolynomial.mem_symmetricSubalgebra]
    intro σ
    have hw : ∀ i, MvPolynomial.rename ⇑σ (lossWeight (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i) =
        lossWeight MvPolynomial.X (σ i) := by
      intro i
      have h := map_root_derivative_weight (MvPolynomial.rename ⇑σ : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ).toRingHom
        MvPolynomial.X i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at h
      rw [h]
      exact root_derivative_weight_perm MvPolynomial.X σ i
    simp only [P, map_sum, map_pow, hw]
    exact Equiv.sum_comp σ fun i => lossWeight MvPolynomial.X i ^ E
  obtain ⟨ρ, hρ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin N) (R := ℤ) (n := N) (by simp) ⟨P, hsymm⟩
  have hSymmetricHomComp : (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.comp (MvPolynomial.esymmAlgHom (Fin N) ℤ N) =
      MvPolynomial.aeval fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    ext i
    simp [MvPolynomial.esymmAlgHom]
  have hAevalEsymmEqP : MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1)) ρ = P := by
    rw [← hSymmetricHomComp, AlgHom.comp_apply, hρ]
    rfl
  let c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have hc : ∀ i : Fin N, (-1) ^ ((i : ℕ) + 1) * c (Fin.rev i) = MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    intro i
    have h1 : N - (Fin.rev i : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_rev]
      omega
    simp only [c, coeff_prod_x_sub_c_eq_signed_esymm _ (Fin.rev i).isLt.le, h1, ← mul_assoc, ← mul_pow]
    simp
  let τ : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.aeval (fun i : Fin N => (-1) ^ ((i : ℕ) + 1) * MvPolynomial.X (Fin.rev i)) ρ
  have hτ : MvPolynomial.aeval c τ = P := by
    rw [← hAevalEsymmEqP, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, hc]
  refine ⟨τ, fun S _ ε => ?_⟩
  have hProdCoeffEqAeval : (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) = fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := map_coeff_prod_X_sub_C (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [hProdCoeffEqAeval, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, hτ]
  simp only [P, map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := map_root_derivative_weight (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

end ArithmeticCore.V.PeriodRepresentation
