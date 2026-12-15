/- Reading edition
Defines the sum of absolute coefficients of integer multivariate polynomials and proves
bounds under addition, finite summation, negation and variable renaming.
-/

import P.Vojta.S.SizedDerivationFrame
import P.Vojta.B.BlockSystemsAndGenericCoordinateModels

section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta

namespace HypersurfaceHeightBound

def coeffL1Norm11 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_l1_norm_eq_sum_of_support_subset10 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    coeffL1Norm11 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeff_l1_norm_add_le14 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffL1Norm11 (P + Q) ≤
    coeffL1Norm11 P + coeffL1Norm11 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset10 (P + Q) _ support_add, coeff_l1_norm_eq_sum_of_support_subset10 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeff_l1_norm_eq_sum_of_support_subset10 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_l1_norm_sum_le14 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm11 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1Norm11 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1Norm11]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_l1_norm_add_le14 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_l1_norm_monomial6 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffL1Norm11 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffL1Norm11]
  · simp [coeffL1Norm11, support_monomial, hc]

theorem coeff_l1_norm_neg7 {σ : Type} (P : MvPolynomial σ ℤ) : coeffL1Norm11 (-P) = coeffL1Norm11 P := by
  simp [coeffL1Norm11, support_neg]

theorem coeff_l1_norm_rename_le5 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : coeffL1Norm11 (rename e P) ≤
    coeffL1Norm11 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le14 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, coeff_l1_norm_monomial6]

theorem bounded_rename22 {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded2 g P) :
    Bounded2 g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (coeff_l1_norm_rename_le5 e P).trans h.2⟩

theorem bounded_neg2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (coeff_l1_norm_neg7 P).le.trans h.2⟩

end HypersurfaceHeightBound

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
